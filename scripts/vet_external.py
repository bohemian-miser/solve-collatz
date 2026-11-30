#!/usr/bin/env python3
"""Check an outside Lean repository before we cite or import it (`frontier/PRIOR_WORK.toml`).

Clones REPO at REV into a scratch directory and reports, as one JSON object:
  * the toolchain and whether it matches ours,
  * every `sorry`, `admit`, `native_decide`, `axiom`, `set_option`, `implemented_by`, `extern`,
    `unsafe`, `meta`, `opaque`, `partial`, `#eval`, `run_tac`/`run_cmd`/`by_elab`,
    `ofReduceBool`, and `trustCompiler` in its sources (comment/string/Char-aware),
  * with `--build`: whether `lake build ROOT` succeeds and, for every declaration (including
    `_private.*` declarations) in every module of the project that the build compiled, any axiom
    outside `propext`, `Classical.choice`, `Quot.sound` plus any `ConstantInfo.isUnsafe`
    declaration. ROOT is anything `lake build` accepts: a module, or a library whose modules have
    other names (`[[lean_lib]]` with `roots` or `srcDir`). `--decl NAME` (repeatable) also prints
    the axioms of one fully qualified declaration.

`audit` in the report is `OK` only if the audit ran and saw at least one declaration; `FAIL` means
the axioms are unchecked, whatever `nonstandard_axioms` says. The exit code is 1 when the build or
the audit failed.

The scan is cheap. `--build` compiles the whole outside project and can take hours; run it from
the `vet-external` GitHub workflow or a rented machine, not a laptop or small home server.

Usage:
  python3 scripts/vet_external.py https://github.com/owner/repo --rev <sha> --root Pkg
  python3 scripts/vet_external.py https://github.com/owner/repo --rev <sha> --root Pkg --build
  python3 scripts/vet_external.py <url> --rev <sha> --root Lib --build --decl Ns.main_theorem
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
    "axiom": re.compile(r"\baxiom\b"),
    "set_option": re.compile(r"\bset_option\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "extern": re.compile(r"\bextern\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "meta": re.compile(r"\bmeta\b"),
    "opaque": re.compile(r"\bopaque\b"),
    "partial": re.compile(r"\bpartial\b"),
    "#eval": re.compile(r"#eval\b"),
    "metaprogramming": re.compile(r"\brun_tac\b|\brun_cmd\b|\bby_elab\b"),
    "ofReduceBool": re.compile(r"\b(?:Lean\s*\.\s*)?ofReduceBool\b"),
    "trustCompiler": re.compile(r"\b(?:Lean\s*\.\s*)?trustCompiler\b"),
}
CHAR_ESC_RE = re.compile(r"^'\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)'")

# `{imports}`: one import per module to load. `{mods}`: the modules whose declarations are audited
# (a module under `{root}` is audited too). `{decls}`: declarations reported one by one.
AUDIT_SCRIPT = """import Lean
{imports}
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods : Array Name := #[{mods}]
  let decls : Array Name := #[{decls}]
  let line (c : Name) : CommandElabM String := do
    let axs ← liftCoreM (collectAxioms c)
    return c.toString ++ " " ++ " ".intercalate (axs.toList.map toString)
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless mods.contains mod || (`{root}).isPrefixOf mod do continue
    IO.println ("MODULE " ++ mod.toString)
    for c in md.constNames do
      if !c.isInternalDetail || isPrivateName c then
        IO.println ("AXIOMS " ++ (← line c))
        if ((env.find? c).map (·.isUnsafe) |>.getD false) then
          IO.println ("UNSAFE " ++ c.toString)
  for d in decls do
    if env.contains d then IO.println ("DECL " ++ (← line d))
    else IO.println ("MISSING " ++ d.toString)
"""
AUDIT_FILE = "VetExternalAudit.lean"
SIMPLE_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def strip_comments(text: str) -> str:
    """Strip nested `/- ... -/` and `--` comments while masking string and `Char` literals."""
    out: list[str] = []
    depth = 0
    in_string = False
    i = 0
    n = len(text)
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
                continue
            if text[i : i + 2] == "-/":
                depth -= 1
                i += 2
                continue
            if text[i] == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            if text[i] == "\\" and i + 1 < n:
                out.append("\n" if text[i + 1] == "\n" else "  ")
                i += 2
                continue
            if text[i] == '"':
                in_string = False
                out.append('"')
                i += 1
                continue
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
            continue

        if text[i] == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_?!'")):
            m_esc = CHAR_ESC_RE.match(text[i:])
            if m_esc:
                span = len(m_esc.group(0))
                out.append(" " * span)
                i += span
                continue
            if i + 2 < n and text[i + 1] not in ("'", "\\", "\n") and text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        if text[i] == '"':
            in_string = True
            out.append('"')
            i += 1
            continue
        if text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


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


def lean_name(dotted: str) -> str:
    """A Lean name literal, quoting components that are not plain identifiers."""
    parts = [c if SIMPLE_IDENT.fullmatch(c) else f"«{c}»" for c in dotted.split(".")]
    return "`" + ".".join(parts)


def built_modules(src: pathlib.Path) -> list[str]:
    """Modules of the project itself that `lake build` compiled, read off its `.olean` files.

    Dependencies build under `.lake/packages`, so they are not listed. A library need not have a
    module of its own name, which is why the modules are not derived from `--root`.
    """
    for lib in (src / ".lake" / "build" / "lib" / "lean", src / ".lake" / "build" / "lib"):
        if lib.is_dir():
            return sorted(".".join(p.relative_to(lib).with_suffix("").parts)
                          for p in lib.rglob("*.olean"))
    return []


def audit(src: pathlib.Path, root: str, decls: list[str], lake: str) -> dict:
    mods = built_modules(src)
    script = src / AUDIT_FILE
    script.write_text(AUDIT_SCRIPT.format(
        imports="\n".join(f"import {lean_name(m)[1:]}" for m in mods or [root]),
        mods=", ".join(lean_name(m) for m in mods), root=lean_name(root)[1:],
        decls=", ".join(lean_name(d) for d in decls)), encoding="utf-8")
    res = subprocess.run([lake, "env", "lean", script.name], cwd=src, capture_output=True,
                         text=True)
    script.unlink()
    audited, count, bad, unsafe_decls, decl_axioms, missing = [], 0, {}, [], {}, []
    for line in res.stdout.splitlines():
        kind, _, rest = line.partition(" ")
        parts = rest.split()
        if kind == "MODULE":
            audited.append(rest)
        elif kind == "AXIOMS":
            count += 1
            extra = sorted(set(parts[1:]) - ALLOWED)
            if extra:
                bad[parts[0]] = extra
        elif kind == "UNSAFE":
            unsafe_decls.append(rest)
        elif kind == "DECL":
            decl_axioms[parts[0]] = sorted(parts[1:])
        elif kind == "MISSING":
            missing.append(rest)
    ran = res.returncode == 0
    out = {"audit": "OK" if ran and count > 0 and not missing else "FAIL", "audit_ran": ran,
           "modules": audited, "declarations": count, "nonstandard_axioms": bad,
           "unsafe_decls": unsafe_decls}
    if decls:
        out["decl_axioms"] = decl_axioms
    if missing:
        out["decl_missing"] = missing
    if out["audit"] == "FAIL":
        out["audit_log_tail"] = (res.stdout + res.stderr)[-3000:]
    return out


def build_and_audit(src: pathlib.Path, root: str, decls: list[str] | None = None) -> dict:
    lake = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / "lake")
    manifest = src / "lake-manifest.json"
    if manifest.exists() and "mathlib" in manifest.read_text().lower():
        subprocess.run([lake, "exe", "cache", "get"], cwd=src, capture_output=True, text=True)
    res = subprocess.run([lake, "build", root], cwd=src, capture_output=True, text=True)
    if res.returncode != 0:
        return {"build": "FAIL", "log_tail": (res.stdout + res.stderr)[-3000:]}
    return {"build": "OK", **audit(src, root, decls or [], lake)}


def vet(url: str, rev: str, root: str | None, build: bool,
        decls: list[str] | None = None) -> dict:
    if url.startswith("-"):
        raise ValueError(f"Refusing git URL starting with '-': {url!r}")
    if rev.startswith("-"):
        raise ValueError(f"Refusing git revision starting with '-': {rev!r}")
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / "repo"
        subprocess.run(
            ["git", "clone", "--quiet", "--filter=blob:none", "--", url, str(src)],
            check=True,
        )
        sha = subprocess.run(
            ["git", "rev-parse", "--verify", "--end-of-options", f"{rev}^{{commit}}"],
            cwd=src, capture_output=True, text=True, check=True,
        ).stdout.strip()
        subprocess.run(["git", "checkout", "--quiet", "--detach", sha], cwd=src, check=True)
        tc = src / "lean-toolchain"
        theirs = tc.read_text().strip() if tc.exists() else None
        ours = (REPO_ROOT / "lean-toolchain").read_text().strip()
        report = {"url": url, "rev": sha, "root": root, "toolchain": theirs,
                  "toolchain_matches_ours": theirs == ours,
                  "uses_mathlib": "mathlib" in (src / "lake-manifest.json").read_text().lower()
                  if (src / "lake-manifest.json").exists() else False,
                  "flags": {k: v for k, v in scan(src).items() if v}}
        if build:
            report.update(build_and_audit(src, root, decls))
    return report


def self_test_scan() -> bool:
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp)
        (src / "A.lean").write_text(
            "\n".join([
                "/- outer /- nested sorry -/ admit -/",
                "/- a",
                "-/ theorem x : True := by sorry -- real",
                "-- /-",
                "theorem y : 1 = 1 := by native_decide",
                "def s : String := \"sorry axiom opaque partial #eval\"",
                "def c1 : Char := '\"'",
                "def c2 : Char := '\\\"'",
                "public axiom p_ax : False",
                "private axiom pr_ax : False",
                "protected axiom pt_ax : False",
                "@[simp] axiom attr_ax : False",
                "@[implemented_by fast] def slow : Nat := 0",
                "@[extern \"c_fn\"] opaque ext_fn : Nat → Nat",
                "private unsafe def u_def : Nat := 0",
                "public meta def m_def : Nat := 0",
                "partial def p_def (n : Nat) : Nat := p_def (n + 1)",
                "#eval IO.println \"hi\"",
                "theorem t_tac : True := by run_tac pure ()",
                "theorem t_orb := Lean.ofReduceBool",
                "theorem t_tc := trustCompiler",
                "section; set_option maxHeartbeats 0 in theorem t_opt : True := trivial",
            ]) + "\n",
            encoding="utf-8",
        )
        hits = scan(src)
    expected = {
        "sorry": ["A.lean:3"],
        "admit": [],
        "native_decide": ["A.lean:5"],
        "axiom": ["A.lean:9", "A.lean:10", "A.lean:11", "A.lean:12"],
        "implemented_by": ["A.lean:13"],
        "extern": ["A.lean:14"],
        "opaque": ["A.lean:14"],
        "unsafe": ["A.lean:15"],
        "meta": ["A.lean:16"],
        "partial": ["A.lean:17"],
        "#eval": ["A.lean:18"],
        "metaprogramming": ["A.lean:19"],
        "ofReduceBool": ["A.lean:20"],
        "trustCompiler": ["A.lean:21"],
        "set_option": ["A.lean:22"],
    }
    ok = all(hits.get(k) == v for k, v in expected.items())
    print("PASS: vet_external scan catches all escape hatches and handles nested comments/strings/Chars."
          if ok else f"FAIL: vet_external scan: {hits}", file=sys.stdout if ok else sys.stderr)
    return ok


# A project whose library `Papers` has no module called `Papers`: its sources are in `src/` and
# its roots are `Helper` and `Main59`. The library `Other` is not built.
SELF_TEST_PROJECT = {
    "lakefile.toml": 'name = "vettest"\n\n[[lean_lib]]\nname = "Papers"\nsrcDir = "src"\n'
                     'roots = ["Helper", "Main59"]\n\n[[lean_lib]]\nname = "Other"\nsrcDir = "other"\n'
                     'roots = ["Unused"]\n',
    "src/Helper.lean": "theorem helper_ok : 1 + 1 = 2 := rfl\n"
                       "theorem helper_sorry : 1 = 2 := sorry\n"
                       "private axiom priv_ax : False\n"
                       "private theorem priv_sorry : False := by sorry\n"
                       "unsafe def bad_unsafe : Nat := 42\n",
    "src/Main59.lean": "import Helper\nnamespace Vet\ntheorem main_ok : 2 + 2 = 4 := rfl\n"
                       "theorem main_bad : 1 = 2 := helper_sorry\nend Vet\n",
    "other/Unused.lean": "theorem unused : False := sorry\n",
}


def self_test_build() -> bool:
    """Build and audit SELF_TEST_PROJECT (a few seconds; skipped when `lake` is not installed)."""
    lake = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / "lake")
    if not pathlib.Path(lake).exists():
        print("SKIP: vet_external build self-test (no lake on this machine).")
        return True
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp)
        shutil.copy(REPO_ROOT / "lean-toolchain", src / "lean-toolchain")
        for name, text in SELF_TEST_PROJECT.items():
            (src / name).parent.mkdir(parents=True, exist_ok=True)
            (src / name).write_text(text, encoding="utf-8")
        rep = build_and_audit(src, "Papers", ["Vet.main_ok", "Vet.main_bad"])
        absent = audit(src, "Papers", ["Vet.no_such_theorem"], lake) if rep["build"] == "OK" else {}
    ns = rep.get("nonstandard_axioms", {})
    ok = (rep.get("audit") == "OK" and rep["modules"] == ["Helper", "Main59"]
          and ns.get("helper_sorry") == ["sorryAx"]
          and ns.get("Vet.main_bad") == ["sorryAx"]
          and "_private.Helper.0.priv_ax" in ns
          and ns.get("_private.Helper.0.priv_sorry") == ["sorryAx"]
          and "bad_unsafe" in rep.get("unsafe_decls", [])
          and rep["decl_axioms"] == {"Vet.main_ok": [], "Vet.main_bad": ["sorryAx"]}
          and absent.get("audit") == "FAIL"
          and absent.get("decl_missing") == ["Vet.no_such_theorem"])
    print(f"PASS: vet_external audits a library with no module of its own name "
          f"({rep.get('declarations')} declarations, private axioms/sorryAx & unsafe caught, "
          f"missing --decl reported)." if ok
          else f"FAIL: vet_external build self-test: {rep} {absent}",
          file=sys.stdout if ok else sys.stderr)
    return ok


def self_test() -> int:
    return 0 if self_test_scan() and self_test_build() else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("url", nargs="?")
    ap.add_argument("--rev", default="HEAD")
    ap.add_argument("--root", help="what to `lake build` in the outside project: a module or a "
                                   "library name")
    ap.add_argument("--decl", action="append", default=[], metavar="NAME",
                    help="with --build: also print the axioms of this fully qualified declaration "
                         "(repeatable)")
    ap.add_argument("--build", action="store_true", help="also build and audit (slow)")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if not args.url:
        ap.error("url is required")
    if args.build and not args.root:
        ap.error("--build needs --root")
    if args.decl and not args.build:
        ap.error("--decl needs --build")
    report = vet(args.url, args.rev, args.root, args.build, args.decl)
    print(json.dumps(report, indent=2))
    return 1 if report.get("build") == "FAIL" or report.get("audit") == "FAIL" else 0


if __name__ == "__main__":
    sys.exit(main())
