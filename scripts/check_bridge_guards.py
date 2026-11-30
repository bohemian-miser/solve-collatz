#!/usr/bin/env python3
"""Hard CI source and staging hygiene guard for all Mathlib bridge packages under `bridge/`."""

from __future__ import annotations

import argparse
import pathlib
import re
import sys
import tempfile

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from check_source_guards import _strip_line_comments_and_strings  # noqa: E402

FORBIDDEN = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\baxiom\b"), "axiom"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\b(?:Lean\s*\.\s*)?ofReduceBool\b"), "Lean.ofReduceBool"),
    (re.compile(r"\b(?:Lean\s*\.\s*)?trustCompiler\b"), "Lean.trustCompiler"),
    (re.compile(r"\bimplemented_by\b"), "implemented_by"),
    (re.compile(r"\bextern\b"), "extern"),
    (re.compile(r"\bset_option\b"), "set_option"),
    (re.compile(r"\berw\b"), "erw"),
    (re.compile(r"\b(?:meta|unsafe)\b"), "meta/unsafe"),
    (re.compile(r"\bopaque\b"), "opaque"),
    (re.compile(r"\bpartial\b"), "partial"),
    (re.compile(r"\brun_tac\b|\brun_cmd\b|\bby_elab\b"), "metaprogramming escape hatch"),
]
EVAL_RE = re.compile(r"#eval\b")
COLLECT_AXIOMS_RE = re.compile(r"\bcollectAxioms\b")
CP_A_RE = re.compile(r"\bcp\b[^\n]*-a\b|\"-a\"")


def check_lean_file(path: pathlib.Path, *, allow_eval: bool = False) -> tuple[list[str], bool]:
    """Check a bridge Lean file for forbidden constructs; also report if `collectAxioms` appeared."""
    errs: list[str] = []
    has_collect_axioms = False
    lines = path.read_text(encoding="utf-8").splitlines()
    comment_depth = 0
    in_string = False

    for idx, line in enumerate(lines, 1):
        code_part, comment_depth, in_string, quote_in_comment = _strip_line_comments_and_strings(
            line, comment_depth, in_string
        )
        if quote_in_comment:
            errs.append(f"{path}:{idx}: double quote inside comment/docstring")
        if not code_part.strip():
            continue

        for pat, label in FORBIDDEN:
            if pat.search(code_part):
                errs.append(f"{path}:{idx}: forbidden construct `{label}`")

        if not allow_eval and EVAL_RE.search(code_part):
            errs.append(f"{path}:{idx}: forbidden construct `#eval` outside Bridge/Audit.lean")

        if COLLECT_AXIOMS_RE.search(code_part):
            has_collect_axioms = True

    return errs, has_collect_axioms


def check_lakefile(path: pathlib.Path) -> list[str]:
    """Verify `bridge/*/lakefile.*` does not use raw `cp -a` artifact copying."""
    errs: list[str] = []
    for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if "cp -a" in line or CP_A_RE.search(line):
            errs.append(f"{path}:{idx}: forbidden `cp -a` in lakefile (use pure-Lean staging)")
    return errs


def check_bridge_root(bridge_dir: pathlib.Path) -> tuple[list[str], int]:
    """Audit every package under `bridge/` for source guards, `Bridge/Audit.lean`, and staging."""
    if not bridge_dir.exists():
        return [f"{bridge_dir}: bridge directory does not exist"], 0

    errs: list[str] = []
    checked_files = 0
    pkg_dirs = sorted(p for p in bridge_dir.iterdir() if p.is_dir())
    if not pkg_dirs:
        return [f"{bridge_dir}: no bridge package directories found"], 0

    for pkg in pkg_dirs:
        audit_file = pkg / "Bridge" / "Audit.lean"
        if not audit_file.exists():
            errs.append(f"{pkg}: missing required Bridge/Audit.lean")

        lean_files: list[pathlib.Path] = []
        barrel = pkg / "Bridge.lean"
        if barrel.exists():
            lean_files.append(barrel)
        bridge_sub = pkg / "Bridge"
        if bridge_sub.is_dir():
            lean_files.extend(sorted(bridge_sub.rglob("*.lean")))

        for f in lean_files:
            checked_files += 1
            is_audit = f == audit_file
            file_errs, has_collect = check_lean_file(f, allow_eval=is_audit)
            errs.extend(file_errs)
            if is_audit and not has_collect:
                errs.append(f"{f}: Bridge/Audit.lean must invoke `collectAxioms`")

        for lf in sorted(pkg.glob("lakefile.*")):
            errs.extend(check_lakefile(lf))

    return errs, checked_files


def run_self_test() -> int:
    """Verify bridge guards catch every escape hatch, `#eval` misuse, missing audit, and `cp -a`."""
    with tempfile.TemporaryDirectory(prefix="bridge_guards_selftest_") as tmp:
        bridge = pathlib.Path(tmp) / "bridge"
        pkg = bridge / "demo"
        (pkg / "Bridge").mkdir(parents=True)
        (pkg / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
        (pkg / "Bridge.lean").write_text(
            "\n".join(
                [
                    "/-! Clean bridge barrel mentioning `sorry` and `#eval` safely. -/",
                    "import Bridge.Demo",
                ]
            )
            + "\n",
            encoding="utf-8",
        )
        (pkg / "Bridge" / "Demo.lean").write_text(
            "\n".join(
                [
                    "/- outer /- nested sorry -/ admit -/",
                    'def msg : String := "sorry and axiom and #eval inside string"',
                    "def c_ok : Char := '\"'",
                    "theorem ok_thm : True := by trivial -- comment with unsafe",
                ]
            )
            + "\n",
            encoding="utf-8",
        )
        (pkg / "Bridge" / "Audit.lean").write_text(
            "\n".join(
                [
                    "import Lean",
                    "import Bridge.Demo",
                    "#print axioms ok_thm",
                    "open Lean Elab Command in",
                    "#eval show CommandElabM Unit from do",
                    "  let _ ← liftCoreM (collectAxioms ``ok_thm)",
                ]
            )
            + "\n",
            encoding="utf-8",
        )

        clean_errs, count = check_bridge_root(bridge)
        if clean_errs or count != 3:
            raise AssertionError(f"Unexpected errors on clean bridge pkg: {clean_errs} (count={count})")

        cases = [
            ("sorry", "/- a\n-/ theorem evil : False := by sorry"),
            ("sorry", "-- /-\ntheorem evil : False := by sorry"),
            ("sorry", "/- outer\n/- inner -/\n-/\nsorry"),
            ("admit", "theorem t : True := by admit"),
            ("axiom", "axiom evilAx : False"),
            ("axiom", "private axiom privAx : False"),
            ("native_decide", "theorem t : True := by native_decide"),
            ("Lean.ofReduceBool", "theorem t := Lean.ofReduceBool"),
            ("Lean.ofReduceBool", "open Lean in\ntheorem t := ofReduceBool"),
            ("Lean.trustCompiler", "theorem t := Lean.trustCompiler"),
            ("Lean.trustCompiler", "open Lean in\ntheorem t := trustCompiler"),
            ("implemented_by", "@[implemented_by fast] def slow : Nat := 0"),
            ("extern", '@[extern "c_fn"] def ext_fn : Nat := 0'),
            ("set_option", "set_option maxHeartbeats 0 in\ntheorem t : True := trivial"),
            ("erw", "theorem t : 1 = 1 := by erw [rfl]"),
            ("meta/unsafe", "private unsafe def bad : Nat := 0"),
            ("meta/unsafe", "public meta def bad : Nat := 0"),
            ("opaque", "opaque myOpq : Nat"),
            ("partial", "partial def loop (n : Nat) : Nat := loop (n + 1)"),
            ("metaprogramming escape hatch", "theorem t : True := by run_tac pure ()"),
            ("metaprogramming escape hatch", "theorem t : True := by run_cmd pure ()"),
            ("metaprogramming escape hatch", "theorem t : True := by_elab pure ()"),
            ("#eval", '#eval IO.println "escaped"'),
            ("sorry", "def c : Char := '\"'\ntheorem t : True := by sorry"),
            ("sorry", "def c : Char := '\\\"'\ntheorem t : True := by sorry"),
        ]
        for expected_label, snippet in cases:
            bad = pkg / "Bridge" / "Bad.lean"
            bad.write_text(snippet + "\n", encoding="utf-8")
            errs, _ = check_lean_file(bad, allow_eval=False)
            if not any(f"forbidden construct `{expected_label}`" in e for e in errs):
                raise AssertionError(f"Failed to catch `{expected_label}` in {snippet!r}: {errs}")
            bad.unlink()

        # `#eval` allowed in Audit.lean, but disallowed in Bridge.lean; forbidden constructs still caught in Audit.lean.
        bad_audit = pkg / "Bridge" / "Audit.lean"
        bad_audit.write_text("axiom sneak : False\n#eval collectAxioms\n", encoding="utf-8")
        errs_audit, _ = check_bridge_root(bridge)
        if not any("forbidden construct `axiom`" in e for e in errs_audit):
            raise AssertionError(f"Failed to catch `axiom` in Audit.lean: {errs_audit}")

        bad_audit.write_text("-- collectAxioms only in comment\n#eval IO.println 1\n", encoding="utf-8")
        errs_collect, _ = check_bridge_root(bridge)
        if not any("must invoke `collectAxioms`" in e for e in errs_collect):
            raise AssertionError(f"Failed to catch missing `collectAxioms` in Audit.lean: {errs_collect}")

        bad_audit.unlink()
        errs_missing_audit, _ = check_bridge_root(bridge)
        if not any("missing required Bridge/Audit.lean" in e for e in errs_missing_audit):
            raise AssertionError(f"Failed to catch missing Audit.lean: {errs_missing_audit}")

        bad_audit.write_text("#eval collectAxioms\n", encoding="utf-8")
        nested = pkg / "Bridge" / "Sub" / "Sneak.lean"
        nested.parent.mkdir(parents=True, exist_ok=True)
        nested.write_text("theorem sneak : False := by sorry\n", encoding="utf-8")
        errs_nested, _ = check_bridge_root(bridge)
        if not any("forbidden construct `sorry`" in e for e in errs_nested):
            raise AssertionError(f"Failed to scan nested Bridge/**/*.lean: {errs_nested}")
        nested.unlink()
        (pkg / "lakefile.lean").write_text(
            'let cpOut ← IO.Process.output { cmd := "cp", args := #["-a", src, dst] }\n',
            encoding="utf-8",
        )
        errs_cp, _ = check_bridge_root(bridge)
        if not any("forbidden `cp -a`" in e for e in errs_cp):
            raise AssertionError(f"Failed to catch `cp -a` in lakefile: {errs_cp}")

        quote_doc = pkg / "Bridge" / "QuoteDoc.lean"
        quote_doc.write_text('/-- Bad "quote" -/\ntheorem t : True := trivial\n', encoding="utf-8")
        errs_quote, _ = check_lean_file(quote_doc, allow_eval=False)
        if not any("double quote inside comment/docstring" in e for e in errs_quote):
            raise AssertionError(f"Failed to catch double quote inside docstring: {errs_quote}")

    print("PASS: scripts/check_bridge_guards.py self-test passed (all bridge guards enforced).")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Hard CI hygiene guard for Mathlib bridge packages")
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."), help="Repository root")
    parser.add_argument("--self-test", action="store_true", help="Run built-in unit self-tests")
    args = parser.parse_args()
    if args.self_test:
        return run_self_test()

    bridge_dir = args.root / "bridge"
    errs, checked = check_bridge_root(bridge_dir)
    if errs:
        for e in errs:
            print("FAIL:", e, file=sys.stderr)
        return 1
    print(f"PASS: Checked {checked} bridge Lean file(s) under {bridge_dir}/ — 0 violations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
