#!/usr/bin/env python3
"""Check one Lean file the way CI would, without building the whole library.

Runs `lake env lean` on FILE with the library's `leanOptions` (so warnings fail, as in CI), a
memory cap, and `#print axioms` for every theorem and def in the file; any axiom outside
`propext`, `Classical.choice`, `Quot.sound` fails. Imports must already be built.

A file that no other file imports yet can be checked as is. To try a snippet against a new
module that is not built, pass `--with SNIPPET.lean`: the snippet is appended to a copy of FILE
and checked together, so you do not have to build the module first.

Set `SOLVE_LEAN_LOCK=<path>` to queue checks behind each other on a shared machine.

Usage:
  python3 scripts/check_file.py Problem/Known/Foo.lean
  python3 scripts/check_file.py Problem/Known/Foo.lean --with /tmp/test.lean
  python3 scripts/check_file.py --self-test
"""

from __future__ import annotations

import argparse
import contextlib
import fcntl
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*"
                     r"(?:theorem|lemma|def|abbrev)\s+([^\s:({\[]+)", re.M)
NS_RE = re.compile(r"^\s*(namespace|end)\s+([A-Za-z0-9_.]+)\s*$", re.M)
MEMORY_MB = int(os.environ.get("SOLVE_LEAN_MEMORY_MB", "3000"))


def lean_options(root: pathlib.Path) -> list[str]:
    lf = root / "lakefile.toml"
    if not lf.exists():
        return []
    opts = tomllib.loads(lf.read_text(encoding="utf-8")).get("leanOptions", {})
    out = []
    for k, v in opts.items():
        if k.startswith("weak."):
            continue
        out.append(f"-D{k}={str(v).lower() if isinstance(v, bool) else v}")
    return out


def decl_names(text: str) -> list[str]:
    """Fully qualified names of declarations, following `namespace`/`end` blocks."""
    names, stack, pos = [], [], 0
    events = sorted([(m.start(), "ns", m) for m in NS_RE.finditer(text)] +
                    [(m.start(), "decl", m) for m in DECL_RE.finditer(text)], key=lambda e: e[0])
    for _, kind, m in events:
        if kind == "ns":
            if m.group(1) == "namespace":
                stack.append(m.group(2))
            elif stack and stack[-1] == m.group(2):
                stack.pop()
        else:
            names.append(".".join(stack + [m.group(1)]))
    return names


@contextlib.contextmanager
def queue():
    lock = os.environ.get("SOLVE_LEAN_LOCK")
    if not lock:
        yield
        return
    with open(lock, "w") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)
        yield


def check(path: pathlib.Path, extra: str = "", root: pathlib.Path = REPO_ROOT) -> tuple[bool, str]:
    text = path.read_text(encoding="utf-8")
    body = text + ("\n" + extra if extra else "")
    tail = "\n".join(f"#print axioms {n}" for n in decl_names(body))
    lake = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / "lake")
    with tempfile.TemporaryDirectory() as tmp:
        f = pathlib.Path(tmp) / path.name
        f.write_text(body + "\n\n" + tail + "\n", encoding="utf-8")
        with queue():
            res = subprocess.run([lake, "env", "lean", *lean_options(root), f"--memory={MEMORY_MB}",
                                  str(f)], cwd=root, capture_output=True, text=True, timeout=900)
    out = res.stdout + res.stderr
    bad = []
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        extra_ax = {a.strip() for a in m.group(2).split(",") if a.strip()} - ALLOWED
        if extra_ax:
            bad.append(f"{m.group(1)}: {sorted(extra_ax)}")
    errors = [l for l in out.splitlines() if ": error" in l or "error:" in l]
    ok = res.returncode == 0 and not errors and not bad
    report = "\n".join(errors[:20] + [f"non-standard axioms: {b}" for b in bad])
    return ok, report or out[-2000:]


def self_test() -> int:
    names = decl_names("namespace A\ntheorem t : True := trivial\nend A\ndef u := 1\n"
                       "@[simp] private theorem v : 1 = 1 := rfl\n")
    ok = names == ["A.t", "u", "v"]
    print("PASS: check_file.py declaration scan." if ok else f"FAIL: check_file.py names {names}",
          file=sys.stdout if ok else sys.stderr)
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("file", nargs="?")
    ap.add_argument("--with", dest="extra", help="Lean snippet appended to a copy of FILE")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if not args.file:
        ap.error("FILE is required")
    os.environ["PATH"] = f"{pathlib.Path.home() / '.elan' / 'bin'}{os.pathsep}{os.environ['PATH']}"
    extra = pathlib.Path(args.extra).read_text(encoding="utf-8") if args.extra else ""
    ok, report = check(pathlib.Path(args.file).resolve(), extra)
    print(("PASS: " if ok else "FAIL: ") + args.file)
    if not ok or report.strip():
        print(report)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
