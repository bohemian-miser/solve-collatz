# `Collatz/Disprove/` — Track B (Proving `CollatzDisproof := ¬ CollatzConjecture`)

Everything in this directory works toward proving `SolveCollatz.CollatzDisproof` (defined in frozen `Challenge.lean`):
```lean
¬ SolveCollatz.CollatzConjecture
```

## Two Routes to a Disproof

1. **Concrete Nontrivial Cycle Certificate (`Cert.lean`, `FastCert.lean`)**
   - `Collatz/Disprove/Cert.lean` provides `NontrivialCycleCert` and the theorem:
     ```lean
     theorem NontrivialCycleCert.disproves_collatz (cert : NontrivialCycleCert) :
         SolveCollatz.CollatzDisproof
     ```
   - Its `returns` field cannot be proved by evaluation for a real cycle: `decide` fails at about 111 steps and `decide +kernel` at 4,000 to 10,000, while every non-trivial cycle has more than 40,328 Collatz steps (186,265,759,595 given Barina's range). See `docs/KERNEL_LIMITS.md`.
   - `Collatz/Disprove/FastCert.lean` is the format search tools emit (`search/cycle_hunter.py`, `emit_lean_cert`): the orbit runs in blocks of Terras steps against a kernel-checked table, split into one declaration per segment. It has been run on long orbits and on rejected non-cycles; no real cycle exists to test it end to end. At its measured speed a cycle of the length Barina's range forces would take about two weeks of kernel time.
   - `Collatz/Disprove/RunCert.lean` (`emit_lean_cert_runs`) checks an orbit one run at a time: `a` odd Terras steps, then `b` even ones, in one kernel round for any `a` and `b`. It beats `FastCert` only when runs are long (m-circuits): one run of 100,000 odd steps takes under 0.1 s against 1.1 s, but an orbit with typical parities is several times slower.
   - `Collatz/Disprove/VecCert.lean` (`emit_lean_cert_vec`) takes only the vector `v` of halving exponents: `vecCycleCheck v` recomputes the start `parityOffset v / (2^S - 3^k)` and checks that its orbit follows `v`. It is sound and complete: `HasNontrivialCycle ↔ ∃ v, vecCycleCheck v = true`. The vector has one entry per odd step, so it is for exact tests of short vectors, not for a cycle of the length Barina's range forces.
   - `Collatz/Disprove/AffineCert.lean` (`segCheck`) composes the affine maps of blocks of runs, squaring for a block repeated `r` times, and checks the whole segment with one divisibility test `2^L ∣ 3^k * n + c`, which forces the parity vector. `4^r + 1 ↦ 3^r + 1` with `r = 10^6` takes about 0.2 s. It cannot shorten a cycle certificate (`vecCycleCheck_of_repeatVec`) and is slower than `runsCheck` on orbits that do not repeat.
   - Do not use `native_decide` or `Lean.ofReduceBool` to verify certificates.

2. **Certified Divergent Orbit (`DISPROVE-DIV-*`)**
   - Prove the existence of an `n > 0` whose orbit never hits `1` — e.g., via an invariant inductive set `S ⊆ ℕ⁺` with `1 ∉ S`, `n ∈ S`, and `∀ x ∈ S, collatzStep x ∈ S`, or a strictly increasing subsequence on a structured family of residues.
   - `Collatz/Core/Basic.lean` already proves `collatzDisproof_of_hasDivergentOrbit`.

## Grounding in Computational Bounds

Track B searches start from what is already known: convergence is verified below $2^{71}$ (Barina), so a non-trivial cycle has at least 186,265,759,595 Collatz steps (`collatzCycle_length_ge_of_barina`, with Barina's range as a hypothesis), and the Lean m-circuit bounds (`Collatz/Prove/Diophantine/MCircuitLifted.lean`) exclude small cycles of each shape. Searches in `search/` should therefore target **structured algebraic families** (Syracuse parity patterns, continued-fraction convergents of $\log_2 3$, LLL / lattice-reduction cycle equations, inductive invariant search) rather than naive brute force from $n = 1$.
