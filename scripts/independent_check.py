#!/usr/bin/env python3
"""Independent second-kernel verification (`DISPROVE-005`) for Lean 4 modules.

Reads `lean_root` and `challenge_file` from `problem.toml`, exports the challenge module and
target modules (default: `<lean_root>.Disprove.*`, or all `<lean_root>` modules with `--all`, or
explicit `--modules ...`) via the Lean toolchain's bundled `leanexport` (NDJSON format 3.1.0),
and verifies them with one or both independent Rust kernels:
  * `con-ron` (`leanprover/con-ron`, Aeneas-verified Rust port of `con-leche`)
  * `nanoda_bin` (`ammkrn/nanoda_lib`, independent Rust type checker)

Optionally runs `con-ron --compare` between the challenge export and the target export to prove
that the exported solution justifies the challenge statement with zero extra axioms or `sorry`.

Usage:
  python3 scripts/independent_check.py --checker con-ron
  python3 scripts/independent_check.py --checker both --compare
  python3 scripts/independent_check.py --modules Challenge Problem.Disprove.Cert --compare
  python3 scripts/independent_check.py --self-test
"""

from __future__ import annotations

import argparse
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import tomllib

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
PERMITTED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def find_binary(name: str, fallback_rel: pathlib.Path) -> str:
    """Resolve an executable on PATH or under a standard home fallback path."""
    found = shutil.which(name)
    if found:
        return found
    candidate = pathlib.Path.home() / fallback_rel
    if candidate.exists():
        return str(candidate)
    return name


def find_lake() -> str:
    """Locate the `lake` executable via PATH or `~/.elan/bin/lake`."""
    lake = find_binary("lake", pathlib.Path(".elan") / "bin" / "lake")
    if not shutil.which(lake) and not pathlib.Path(lake).exists():
        raise FileNotFoundError(f"lake binary not found at {lake}")
    return lake


def ensure_executable(binary: str, label: str) -> str:
    """Ensure a checker binary exists on PATH or as an executable file path."""
    resolved = shutil.which(binary)
    if resolved:
        return resolved
    p = pathlib.Path(binary)
    if p.is_file():
        return str(p)
    raise FileNotFoundError(f"{label} binary not found: {binary!r}")


def load_problem_config(repo_dir: pathlib.Path) -> tuple[str, str]:
    """Read `(lean_root, challenge_module)` from `problem.toml`."""
    cfg = tomllib.loads((repo_dir / "problem.toml").read_text(encoding="utf-8"))
    prob = cfg.get("problem", {})
    lean_root = str(prob.get("lean_root", "Problem"))
    challenge_file = str(prob.get("challenge_file", "Challenge.lean"))
    challenge_mod = ".".join(pathlib.Path(challenge_file).with_suffix("").parts)
    return lean_root, challenge_mod


def discover_modules(root_dir: pathlib.Path, target_prefix: str) -> list[str]:
    """Return sorted module names under `target_prefix` (e.g. `Problem.Disprove`)."""
    parts = target_prefix.split(".")
    base = root_dir.joinpath(*parts)
    if not base.is_dir():
        single = base.with_suffix(".lean")
        return [target_prefix] if single.is_file() else []
    mods = []
    for p in sorted(base.rglob("*.lean")):
        rel = p.relative_to(root_dir).with_suffix("")
        mods.append(".".join(rel.parts))
    return mods


def export_modules(
    repo_dir: pathlib.Path, modules: list[str], out_path: pathlib.Path, lake: str
) -> None:
    """Export `modules` and their transitive dependencies via `lake env leanexport`."""
    with out_path.open("w", encoding="utf-8") as fh:
        res = subprocess.run(
            [lake, "env", "leanexport", *modules],
            cwd=repo_dir,
            stdout=fh,
            stderr=subprocess.PIPE,
            text=True,
            check=False,
        )
    if res.returncode != 0:
        raise RuntimeError(f"leanexport failed ({res.returncode}): {res.stderr.strip()}")


def run_conron(
    conron_bin: str, ndjson_path: pathlib.Path, challenge_ndjson: pathlib.Path | None = None
) -> str:
    """Run `con-ron` in `--verified` mode; fail on non-zero exit or empty export."""
    exe = ensure_executable(conron_bin, "con-ron")
    res = subprocess.run([exe, "--verified", str(ndjson_path)], capture_output=True, text=True, check=False)
    out = (res.stdout + res.stderr).strip()
    if res.returncode != 0 or "accepted 0 declarations" in out:
        raise RuntimeError(f"con-ron failed (rc={res.returncode}): {out}")
    if challenge_ndjson is not None:
        cmp_cmd = [exe, "--verified", "--compare", str(challenge_ndjson), str(ndjson_path)]
        cmp_res = subprocess.run(cmp_cmd, capture_output=True, text=True, check=False)
        cmp_out = (cmp_res.stdout + cmp_res.stderr).strip()
        if cmp_res.returncode != 0:
            raise RuntimeError(f"con-ron --compare failed (rc={cmp_res.returncode}): {cmp_out}")
        out = f"{out}\n{cmp_out}"
    return out


def run_nanoda(nanoda_bin: str, ndjson_path: pathlib.Path, jobs: int = 4) -> str:
    """Run `nanoda_bin` allowing only standard axioms (`propext`, `Classical.choice`, `Quot.sound`)."""
    exe = ensure_executable(nanoda_bin, "nanoda_bin")
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as cfg_fh:
        cfg_path = pathlib.Path(cfg_fh.name)
        json.dump(
            {
                "export_file_path": str(ndjson_path),
                "num_threads": jobs,
                "stack_size_bytes": 67108864,
                "permitted_axioms": PERMITTED_AXIOMS,
                "unpermitted_axiom_hard_error": False,
                "print_axioms": False,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            },
            cfg_fh,
        )
    try:
        res = subprocess.run([exe, str(cfg_path)], capture_output=True, text=True, check=False)
    finally:
        cfg_path.unlink(missing_ok=True)
    out = (res.stdout + res.stderr).strip()
    if res.returncode != 0 or "Checked 0 declarations" in out:
        raise RuntimeError(f"nanoda_bin failed (rc={res.returncode}): {out}")
    return out


def self_test(repo_root: pathlib.Path, conron_bin: str | None, nanoda_bin: str | None) -> int:
    """Verify that the independent checker(s) accept a clean theorem and reject sorry/axiom/native_decide."""
    lake = find_lake()
    tc = (repo_root / "lean-toolchain").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="indep_selftest_") as td:
        root = pathlib.Path(td)
        (root / "lean-toolchain").write_text(tc, encoding="utf-8")
        (root / "lakefile.toml").write_text(
            'name = "indep_selftest"\nversion = "0.1.0"\n'
            'defaultTargets = ["GoodMod", "SorryMod", "AxiomMod", "NativeMod"]\n'
            '[[lean_lib]]\nname = "GoodMod"\n'
            '[[lean_lib]]\nname = "SorryMod"\n'
            '[[lean_lib]]\nname = "AxiomMod"\n'
            '[[lean_lib]]\nname = "NativeMod"\n',
            encoding="utf-8",
        )
        (root / "GoodMod.lean").write_text("theorem ok_thm : 2 + 2 = 4 := rfl\n", encoding="utf-8")
        (root / "SorryMod.lean").write_text("theorem bad_sorry : 1 = 2 := by sorry\n", encoding="utf-8")
        (root / "AxiomMod.lean").write_text("axiom badAx : False\ntheorem bad_ax : False := badAx\n", encoding="utf-8")
        (root / "NativeMod.lean").write_text("theorem bad_nd : 2 + 2 = 4 := by native_decide\n", encoding="utf-8")

        subprocess.run([lake, "build"], cwd=root, check=True, capture_output=True, text=True)

        good_nd = root / "good.ndjson"
        export_modules(root, ["GoodMod"], good_nd, lake)

        bad_exports: dict[str, pathlib.Path] = {}
        for mod in ("SorryMod", "AxiomMod", "NativeMod"):
            out_p = root / f"{mod}.ndjson"
            export_modules(root, [mod], out_p, lake)
            bad_exports[mod] = out_p

        if conron_bin:
            print("con-ron clean:", run_conron(conron_bin, good_nd))
            for mod, p in bad_exports.items():
                try:
                    run_conron(conron_bin, p)
                except RuntimeError as exc:
                    print(f"con-ron rejected {mod}: {exc.args[0].splitlines()[0]}")
                else:
                    raise AssertionError(f"con-ron failed to reject {mod}")

        if nanoda_bin:
            print("nanoda clean:", run_nanoda(nanoda_bin, good_nd, jobs=2))
            for mod, p in bad_exports.items():
                try:
                    run_nanoda(nanoda_bin, p, jobs=2)
                except RuntimeError as exc:
                    print(f"nanoda rejected {mod}: {exc.args[0].splitlines()[0]}")
                else:
                    raise AssertionError(f"nanoda_bin failed to reject {mod}")

    print("PASS: independent_check.py --self-test verified clean accept + sorry/axiom/native_decide reject.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--checker", choices=["con-ron", "nanoda", "both"], default="con-ron")
    ap.add_argument("--conron-bin", default=find_binary("con-ron", pathlib.Path(".local") / "bin" / "con-ron"))
    ap.add_argument("--nanoda-bin", default=find_binary("nanoda_bin", pathlib.Path(".local") / "bin" / "nanoda_bin"))
    ap.add_argument("--modules", action="extend", nargs="+", default=None,
                    help="Explicit Lean module names to export and verify")
    ap.add_argument("--prefix", default=None, help="Module prefix to discover (default: <lean_root>.Disprove)")
    ap.add_argument("--all", action="store_true", help="Check entire <lean_root> instead of Disprove")
    ap.add_argument("--compare", action="store_true", help="Also run `con-ron --compare` against challenge_file")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--repo-root", type=pathlib.Path, default=REPO_ROOT)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    repo = args.repo_root.resolve()
    conron = args.conron_bin if args.checker in ("con-ron", "both") else None
    nanoda = args.nanoda_bin if args.checker in ("nanoda", "both") else None
    if args.self_test:
        return self_test(repo, conron, nanoda)

    lean_root, challenge_mod = load_problem_config(repo)
    if args.modules:
        modules = list(dict.fromkeys(args.modules))
    else:
        prefix = lean_root if args.all else (args.prefix or f"{lean_root}.Disprove")
        modules = list(dict.fromkeys([challenge_mod, *discover_modules(repo, prefix)]))
    if not modules:
        raise RuntimeError("No modules found to export/check.")
    lake = find_lake()

    with tempfile.TemporaryDirectory(prefix="indep_check_") as td:
        tmp = pathlib.Path(td)
        sol_nd = tmp / "solution.ndjson"
        export_modules(repo, modules, sol_nd, lake)
        chal_nd = None
        if args.compare:
            chal_nd = tmp / "challenge.ndjson"
            export_modules(repo, [challenge_mod], chal_nd, lake)

        if conron:
            print(run_conron(conron, sol_nd, chal_nd))
        if nanoda:
            print(run_nanoda(nanoda, sol_nd, jobs=args.jobs))
    return 0


if __name__ == "__main__":
    sys.exit(main())
