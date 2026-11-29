#!/usr/bin/env python3
"""Ratio-bound chain for `Collatz/Known/BarinaCycleBounds.lean` (RANGE-003).

The Lean file bounds `2^p / 3^q` at the convergents `p/q` of `log2 3` without evaluating huge
powers: it checks convergents 9 and 10 directly and then uses `c(i+1) = a(i+1) * c(i) + c(i-1)`,
rounding every bound to a fraction with denominator `10^40`. This script

* prints the generated Lean block (default),
* `--best BITS`: finds the consecutive convergent pair that gives the best Eliahou bound for the
  range `2^BITS` and prints the arguments for `syracuseCycle_bounds_of_ratios`,
* `--check`: checks that the block in the Lean file is what this script generates,
* `--self-test`: rounding checks, the two instances in the Lean file, and `--check`.

Pure integer arithmetic; no floating point and no third-party modules.
"""

from __future__ import annotations

import argparse
import pathlib
import sys

# Partial quotients of log2 3 (OEIS A028507), enough for convergent 22.
CF = [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1, 9]
DIGITS = 40
DEN = 10 ** DIGITS
FIRST = 9  # convergents FIRST and FIRST + 1 are checked directly in the kernel
LEAN_FILE = pathlib.Path(__file__).resolve().parents[2] / "Collatz/Known/BarinaCycleBounds.lean"
BLOCK_END = "/-! ### Instances"


def convergents() -> list[tuple[int, int]]:
    p0, q0, p1, q1 = 1, 0, CF[0], 1
    out = [(p1, q1)]
    for a in CF[1:]:
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        out.append((p1, q1))
    return out


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def chain() -> tuple[list[tuple[int, int]], dict[int, int], dict[int, int]]:
    """Lower and upper numerators (over DEN) for 2^p / 3^q at convergents FIRST..len(CF)-1."""
    cs = convergents()
    lo: dict[int, int] = {}
    hi: dict[int, int] = {}
    for i in (FIRST, FIRST + 1):
        p, q = cs[i]
        lo[i] = DEN * 2 ** p // 3 ** q
        hi[i] = ceil_div(DEN * 2 ** p, 3 ** q)
    for i in range(FIRST + 2, len(CF)):
        n = CF[i]
        lo[i] = lo[i - 1] ** n * lo[i - 2] // DEN ** n
        hi[i] = ceil_div(hi[i - 1] ** n * hi[i - 2], DEN ** n)
        # the two `decide +kernel` side conditions of `powRatioGe_step`
        assert lo[i] * (DEN ** n * DEN) <= lo[i - 1] ** n * lo[i - 2] * DEN
        assert DEN * (hi[i - 1] ** n * hi[i - 2]) <= DEN ** n * DEN * hi[i]
    return cs, lo, hi


def lean_block() -> str:
    cs, lo, hi = chain()
    out: list[str] = []
    w = out.append
    for i in range(FIRST, len(CF)):
        p, q = cs[i]
        if i <= FIRST + 1:
            how, ge_proof, le_proof = "(direct check)", None, None
        else:
            n = CF[i]
            how = f"from\nconvergent {i} = {n} * convergent {i - 1} + convergent {i - 2}"
            step = f"{n} (by decide) (by decide) (by decide)\n    (by decide +kernel)"
            ge_proof = f"  powRatioGe_step ratio_ge_{i - 2} ratio_ge_{i - 1} {step}"
            le_proof = f"  powRatioGe_step ratio_le_{i - 2} ratio_le_{i - 1} {step}"
        for kind, stmt, proof, word in (
            ("ge", f"PowRatioGe 2 3 {p} {q}\n    {lo[i]} (10 ^ {DIGITS})", ge_proof, "a lower"),
            ("le", f"PowRatioGe 3 2 {q} {p}\n    (10 ^ {DIGITS}) {hi[i]}", le_proof, "an upper"),
        ):
            sep = "," if ge_proof else ""
            w(f"/-- `2 ^ {p} / 3 ^ {q}` has {word} bound{sep} {how}. -/")
            if proof is None:
                w(f"theorem ratio_{kind}_{i} : {stmt} := by\n  unfold PowRatioGe; decide +kernel")
            else:
                w(f"theorem ratio_{kind}_{i} : {stmt} :=\n{proof}")
            w("")
    return "\n".join(out) + "\n"


def instance(iu: int, il: int, bits: int) -> dict[str, int] | None:
    """Arguments for `syracuseCycle_bounds_of_ratios`: upper `c iu`, lower `c il`, M = 2^bits."""
    cs, lo, hi = chain()
    (pu, qu), (pl, ql) = cs[iu], cs[il]
    m = 2 ** bits
    ok = (
        pu * ql == pl * qu + 1
        and lo[iu] > DEN
        and hi[il] < DEN
        and qu + ql + qu < 3 * m
        and qu * lo[iu] <= (3 * m - (qu + ql)) * (lo[iu] - DEN)
        and hi[iu] * hi[il] <= 2 * DEN * DEN
    )
    if not ok:
        return None
    return {"pU": pu, "qU": qu, "pL": pl, "qL": ql, "s": pu + pl - 1,
            "k": qu + ql, "S": pu + pl, "len": qu + ql + pu + pl}


def best(bits: int) -> dict[str, int] | None:
    found = None
    for i in range(FIRST, len(CF) - 1):
        for iu, il in ((i, i + 1), (i + 1, i)):
            r = instance(iu, il, bits)
            if r and (found is None or r["k"] > found["k"]):
                found = dict(r, upper=iu, lower=il)
    return found


def file_block() -> str:
    text = LEAN_FILE.read_text(encoding="utf-8")
    start = text.index(f"/-- `2 ^ {convergents()[FIRST][0]} / 3 ^")
    return text[start:text.index(BLOCK_END)]


def self_test() -> None:
    r60, r68 = best(60), best(68)
    assert r60 is not None and (r60["k"], r60["S"], r60["len"]) == (397573379, 630138897,
                                                                   1027712276), r60
    assert r68 is not None and (r68["k"], r68["S"], r68["len"]) == (72057431991, 114208327604,
                                                                   186265759595), r68
    assert best(71) == dict(r68), "2^71 gives nothing beyond 2^68 with these convergents"
    if LEAN_FILE.exists():
        assert file_block() == lean_block(), f"{LEAN_FILE} chain block is stale; regenerate it"
    print("ratio_chain self-test: PASS")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--best", type=int, metavar="BITS", help="best pair for the range 2^BITS")
    ap.add_argument("--check", action="store_true", help="Lean file block matches the generator")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()
    elif args.check:
        if file_block() != lean_block():
            print(f"FAIL: {LEAN_FILE} chain block differs from the generator", file=sys.stderr)
            return 1
        print("PASS")
    elif args.best is not None:
        r = best(args.best)
        print(r if r else f"no convergent pair up to {len(CF) - 1} works for 2^{args.best}")
    else:
        sys.stdout.write(lean_block())
    return 0


if __name__ == "__main__":
    sys.exit(main())
