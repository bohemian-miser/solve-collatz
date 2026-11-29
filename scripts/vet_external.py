#!/usr/bin/env python3
"""Check an outside Lean repository before we cite or import it (`frontier/PRIOR_WORK.toml`).

Clones REPO at REV into a scratch directory and reports, as one JSON object:
  * the toolchain and whether it matches ours,
  * every `sorry`, `admit`, `native_decide`, `axiom` and `set_option` in its sources,
  * with `--build`: whether `lake build ROOT` succeeds and, per declaration under ROOT, any axiom
    outside `propext`, `Classical.choice`, `Quot.sound` (the same check as `audit_axioms.py`).

The scan is cheap. `--build` compiles the whole outside project and can take hours; run it from
the `vet-external` GitHub workflow or a rented machine, not a laptop or small home server.

Usage:
  python3 scripts/vet_external.py https://github.com/owner/repo --rev <sha> --root Pkg
  python3 scripts/vet_external.py https://github.com/owner/repo --rev <sha> --root Pkg --build
  python3 scripts/vet_external.py --self-test
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from audit_axioms import ALLOWED  # noqa: E402

FLAGS = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "axiom": re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s"),
    "set_option": re.compile(r"^\s*set_option\b"),
}
AUDIT_SCRIPT = """import Lean
import {root}
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`{root}).isPrefixOf mod do continue
    for c in md.constNames do
      unless c.isInternalDetail do
        let axs ← liftCoreM (collectAxioms c)
        IO.println ("AXIOMS " ++ c.toString ++ " " ++ " ".intercalate (axs.toList.map toString))
"""


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group().count("\n"), text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def scan(src: pathlib.Path) -> dict[str, list[str]]:
    hits: dict[str, list[str]] = {k: [] for k in FLAGS}
    for f in sorted(src.rglob("*.lean")):
        if ".lake" in f.parts:
            continue
        lines = strip_comments(f.read_text(encoding="utf-8", errors="replace")).splitlines()
        for i, line in enumerate(lines, 1):
            for key, rx in FLAGS.items():
                if rx.search(line):
                    hits[key].append(f"{f.relative_to(src)}:{i}")
    return hits


def build_and_audit(src: pathlib.Path, root: str) -> dict:
    lake = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / "lake")
    for cmd in (["exe", "cache", "get"], ["build", root]):
        res = subprocess.run([lake, *cmd], cwd=src, capture_output=True, text=True)
        if cmd[0] == "build" and res.returncode != 0:
            return {"build": "FAIL", "log_tail": (res.stdout + res.stderr)[-3000:]}
    script = src / "VetExternalAudit.lean"
    script.write_text(AUDIT_SCRIPT.format(root=root), encoding="utf-8")
    res = subprocess.run([lake, "env", "lean", script.name], cwd=src, capture_output=True,
                         text=True)
    decls, bad = 0, {}
    for line in res.stdout.splitlines():
        if line.startswith("AXIOMS "):
            parts = line.split()
            decls += 1
            extra = sorted(set(parts[2:]) - ALLOWED)
            if extra:
                bad[parts[1]] = extra
    return {"build": "OK", "audit_ran": res.returncode == 0, "declarations": decls,
            "nonstandard_axioms": bad}


def vet(url: str, rev: str, root: str | None, build: bool) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / "repo"
        subprocess.run(["git", "clone", "--quiet", "--filter=blob:none", url, str(src)], check=True)
        subprocess.run(["git", "checkout", "--quiet", rev], cwd=src, check=True)
        sha = subprocess.run(["git", "rev-parse", "HEAD"], cwd=src, capture_output=True,
                             text=True).stdout.strip()
        tc = src / "lean-toolchain"
        theirs = tc.read_text().strip() if tc.exists() else None
        ours = (REPO_ROOT / "lean-toolchain").read_text().strip()
        report = {"url": url, "rev": sha, "root": root, "toolchain": theirs,
                  "toolchain_matches_ours": theirs == ours,
                  "uses_mathlib": "mathlib" in (src / "lake-manifest.json").read_text().lower()
                  if (src / "lake-manifest.json").exists() else False,
                  "flags": {k: v for k, v in scan(src).items() if v}}
        if build:
            report.update(build_and_audit(src, root))
    return report


def self_test() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp)
        (src / "A.lean").write_text(
            "/- a sorry in a comment -/\ntheorem x : True := by\n  sorry -- real\n"
            "-- native_decide in a comment\ntheorem y : 1 = 1 := by native_decide\n"
            "axiom bad : False\n", encoding="utf-8")
        hits = scan(src)
    ok = (hits["sorry"] == ["A.lean:3"] and hits["native_decide"] == ["A.lean:5"]
          and hits["axiom"] == ["A.lean:6"])
    print("PASS: vet_external scan finds sorry/native_decide/axiom outside comments." if ok
          else f"FAIL: vet_external scan: {hits}", file=sys.stdout if ok else sys.stderr)
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("url", nargs="?")
    ap.add_argument("--rev", default="HEAD")
    ap.add_argument("--root", help="top-level Lean module of the outside project")
    ap.add_argument("--build", action="store_true", help="also build and audit (slow)")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if not args.url:
        ap.error("url is required")
    if args.build and not args.root:
        ap.error("--build needs --root")
    print(json.dumps(vet(args.url, args.rev, args.root, args.build), indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
