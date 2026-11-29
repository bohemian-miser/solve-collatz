#!/usr/bin/env python3
"""Search and check matrix termination certificates for the Yolcu-Aaronson-Heule system.

Each letter of `f t 0 1 2 S E` (`S` is the start marker, `E` the end marker) gets a map
`v -> M v + c` on `Nat^d`. A certificate passes when every letter has `M[0][0] >= 1` and on
every rule the right side's matrix and vector are at most the left side's entrywise, with
`c[0]` strictly smaller. For `d = 1` this is `affCheck` in `Collatz/Known/RewritingCert.lean`;
for `d = 2` it is `lin2Check` in `Collatz/Known/RewritingMatrixCert.lean`.

  python3 search/rewriting_cert.py --drop 3 --dim 2 --max-entry 3   # z3 search, prints Lean
  python3 search/rewriting_cert.py --self-test                      # needs no z3

`--drop i` removes rule `i` (counting from 0, the order of `yahRules`). The search needs the
`z3-solver` Python package; the self-test checks the certificates used in Lean without it.
"""

from __future__ import annotations

import argparse
import sys

LETTERS = "ft012SE"
LEAN_NAME = {"f": ".f", "t": ".t", "0": ".d0", "1": ".d1", "2": ".d2", "S": ".start",
             "E": ".stop"}
RULES = [("fE", "E"), ("tE", "2E"), ("f0", "0f"), ("f1", "0t"), ("f2", "1f"), ("t0", "1t"),
         ("t1", "2f"), ("t2", "2t"), ("S0", "St"), ("S1", "Sff"), ("S2", "Sft")]

# Certificates proved in Lean: rule dropped -> {letter: (matrix rows, vector)}.
KNOWN = {
    1: {"f": ([[1]], [1]), "t": ([[1]], [1]), "0": ([[2]], [0]), "1": ([[2]], [0]),
        "2": ([[2]], [0]), "S": ([[1]], [3]), "E": ([[1]], [0])},
    3: {"f": ([[1, 1], [0, 0]], [1, 0]), "t": ([[2, 2], [0, 2]], [0, 2]),
        "0": ([[3, 0], [0, 3]], [3, 0]), "1": ([[2, 2], [0, 0]], [1, 0]),
        "2": ([[2, 3], [0, 1]], [1, 0]), "S": ([[2, 2], [1, 1]], [2, 2]),
        "E": ([[2, 2], [1, 1]], [1, 1])},
}


def rules_without(drop: int) -> list[tuple[str, str]]:
    return [r for i, r in enumerate(RULES) if i != drop]


def word_map(interp, word, mul, add, d):
    """Map of `word` read left to right (first letter applied first), as (matrix, vector)."""
    a = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    v = [0] * d
    for s in word:
        m, c = interp[s]
        a = [[add([mul(m[i][k], a[k][j]) for k in range(d)]) for j in range(d)]
             for i in range(d)]
        v = [add([mul(m[i][k], v[k]) for k in range(d)] + [c[i]]) for i in range(d)]
    return a, v


def check(interp, drop: int) -> bool:
    """The certificate check of the Lean files, on plain integers."""
    d = len(interp["f"][1])
    if any(interp[s][0][0][0] < 1 for s in LETTERS):
        return False
    for l, r in rules_without(drop):
        al, vl = word_map(interp, l, lambda x, y: x * y, sum, d)
        ar, vr = word_map(interp, r, lambda x, y: x * y, sum, d)
        if any(ar[i][j] > al[i][j] for i in range(d) for j in range(d)):
            return False
        if any(vr[i] > vl[i] for i in range(d)) or not vr[0] < vl[0]:
            return False
    return True


def search(drop: int, d: int, bound: int, timeout_ms: int):
    """z3 search for a certificate with entries in `0..bound`; None when unsat or timed out."""
    import z3

    s = z3.Solver()
    s.set("timeout", timeout_ms)
    m = {a: [[z3.Int(f"M{a}{i}{j}") for j in range(d)] for i in range(d)] for a in LETTERS}
    c = {a: [z3.Int(f"c{a}{i}") for i in range(d)] for a in LETTERS}
    for a in LETTERS:
        for x in [e for row in m[a] for e in row] + c[a]:
            s.add(x >= 0, x <= bound)
        s.add(m[a][0][0] >= 1)
    interp = {a: (m[a], c[a]) for a in LETTERS}
    for l, r in rules_without(drop):
        al, vl = word_map(interp, l, lambda x, y: x * y, z3.Sum, d)
        ar, vr = word_map(interp, r, lambda x, y: x * y, z3.Sum, d)
        s.add(*[al[i][j] >= ar[i][j] for i in range(d) for j in range(d)])
        s.add(*[vl[i] >= vr[i] for i in range(d)], vl[0] > vr[0])
    if s.check() != z3.sat:
        return None
    md = s.model()
    val = lambda x: md.eval(x, model_completion=True).as_long()
    return {a: ([[val(e) for e in row] for row in m[a]], [val(e) for e in c[a]])
            for a in LETTERS}


def lean_def(interp) -> str:
    """The cases of a `Letter → Lin2` definition (dimension 2 only)."""
    lines = []
    for a in LETTERS:
        (r1, r2), (c1, c2) = interp[a]
        lines.append(f"  | {LEAN_NAME[a]} => ⟨{r1[0]}, {r1[1]}, {r2[0]}, {r2[1]}, {c1}, {c2}⟩")
    return "\n".join(lines)


def self_test() -> None:
    for drop, cert in KNOWN.items():
        assert check(cert, drop), f"certificate for drop {drop} fails"
        assert not check(cert, -1), "check accepts the full system"
    print("PASS: rewriting_cert certificates", sorted(KNOWN))
    try:
        import z3  # noqa: F401
    except ImportError:
        print("SKIP: z3 not installed, search not tested")
        return
    found = search(1, 1, 3, 60000)
    assert found is not None and check(found, 1), "z3 search missed the drop-1 certificate"
    print("PASS: rewriting_cert z3 search (drop 1, dim 1)")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--drop", type=int)
    ap.add_argument("--dim", type=int, default=2)
    ap.add_argument("--max-entry", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=60, help="seconds")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()
    if a.self_test:
        self_test()
        return
    if a.drop is None:
        ap.error("--drop or --self-test is required")
    found = search(a.drop, a.dim, a.max_entry, a.timeout * 1000)
    if found is None:
        print(f"none found (drop {a.drop}, dim {a.dim}, entries <= {a.max_entry})")
        sys.exit(1)
    assert check(found, a.drop)
    print(found)
    if a.dim == 2:
        print(lean_def(found))


if __name__ == "__main__":
    main()
