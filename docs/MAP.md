# Research map

What is known about the Collatz conjecture, what this repo has formalized, and where work can go next.
Read this before claiming a node in `frontier/FRONTIER.toml`.

Figures marked † were taken from memory during the first survey (2026-11-28) and still need checking
against the original paper. Fixing one is a good first PR (CLEAN-002): replace the † with a page or
theorem number.

Cycle lengths are counted in one of two ways, and every bound below says which. A cycle with `k` odd
steps and `S` halvings has `k + S` **Collatz steps** (`n ↦ n/2`, `3n+1`; this is `collatzIter` and
`SyracuseCycle.collatzLen`) and `S` **`T`-steps** (`T(n) = n/2` or `(3n+1)/2`, the map Eliahou,
Simons–de Weger and Hercher use). For example the `2^68` bound is 186,265,759,595 Collatz steps,
which is 114,208,327,604 `T`-steps.

## 1. The shape of the problem

Every Lean result about cycles, here and in the literature, needs the same two inputs:

- **A verified range `B`:** every `n < B` reaches 1. A smallest cycle element must then be at least `B`.
- **A Diophantine bound:** a lower bound on `2^S - 3^k` when `2^S > 3^k`. Steiner, Simons and Simons–de
  Weger get this from Baker's theory of linear forms in logarithms. In this repo it appears as the
  hypothesis `hBaker`.

Continued fractions of `log2 3` turn these two inputs into cycle theorems, and the repo already has
that step (`eliahou_cf_elimination`, `mCircuit_cf_elimination_bernoulli`, the `hBaker` reductions).
What it lacks is either input at full strength:

| Input | Literature | This repo (kernel-checked) |
|---|---|---|
| Verified range | `2^71` (Barina 2025) | `2^28` (`Range.finiteStoppingTime_lt_two_pow_28`, by `decide +kernel` in buckets); `2^68` or `2^71` enter as named hypotheses |
| Diophantine bound | Baker / Rhin-type bounds, explicit constants† | hypothesis `hBaker`, not proved |

Density results (Terras, Korec, Tao) are a separate line. They show the set of exceptions is thin but
cannot rule out a single cycle or divergent orbit, which would form a density-zero set. Every proof also
has to use something specific to 3, because `5n+1` has non-trivial cycles and Conway showed that
generalized Collatz maps are undecidable.

## 2. Literature

| Result | Statement | Reference | Formalized here? | Effort to formalize |
|---|---|---|---|---|
| Terras, Everett | Density 1 of n with finite stopping time | Acta Arith. 30 (1976); Adv. Math. 25 (1977) | Yes (`terras_hasNaturalDensityOne`) | done |
| Korec | Almost all n drop below `n^c` for every `c > log_4 3` | Math. Slovaca 44 (1994)† | Yes, with a power-saving rate (`korec_general_power_saving`) | done |
| Krasikov–Lagarias | `#{n ≤ x : n reaches 1} ≥ x^0.84` | Acta Arith. 109 (2003)† | No (DENS-001) | months; LP certificate |
| Tao | Almost all orbits (log density) get below any `f(n) → ∞` | Forum Math. Pi 10 (2022) | Formalized elsewhere (gotrevor/tao-collatz, ProofAtlas), not yet vetted by us | import, see `frontier/PRIOR_WORK.toml` |
| Steiner | No non-trivial 1-cycle | Manitoba Conf. 1977† | For `k ≤ 10,781,273` odd steps; full result assumes `hBaker` | months with a Diophantine bound |
| Simons | No 2-cycle | Proc. AMS 133 (2005)† | Lower bound only (`k₁+k₂ > 64,497,106` odd steps); full result assumes `hBaker` | as above |
| Simons–de Weger | No m-cycle for `m ≤ 68` (later 75) | Acta Arith. 117 (2005)† | Lower bounds on length only (e.g. `> 14,935` odd steps for `m ≤ 68`) | as above, plus LLL |
| Hercher | No m-cycle for `m ≤ 91` | J. Integer Seq. 26 (2023) 23.3.5, arXiv:2201.00406 | No | as above, plus `2^68` |
| Eliahou | With range `2^40`, cycle length ≥ 17,087,915 `T`-steps | Discrete Math. 118 (1993)† | Same method: kernel range `2^28` gives ≥ 40,328 Collatz steps (24,727 `T`-steps), no hypotheses; cited range `2^68` gives ≥ 186,265,759,595 Collatz steps (114,208,327,604 `T`-steps) | done |
| Barina | Every `n < 2^71` reaches 1 | J. Supercomputing 81 (2025) | `n < 2^28` in the kernel; `2^71` as a named hypothesis | `2^71` is not realistic in the kernel |
| Angeltveit | Faster verification algorithm (2^N to 2^(N+1) in under 2× the time) | arXiv:2602.10466 (2026) | No | algorithmic |
| Lagarias, Bernstein | Map on `ℤ_2` is conjugate to the shift; explicit inverse | Monthly 92 (1985); Proc. AMS 121 (1994)† | Finite form at every level `2^k` (`BernsteinInverse.lean`); in `ℤ_2`, rational periodic points only (`universal_twoAdic_periodicPoint`) | weeks to months; needs Mathlib `ℤ_[2]` |
| Monks | Collatz holds iff it holds on any arithmetic progression | Proc. AMS 134 (2006) 2861–2872† | For differences `2^e·3^f` (`collatzConjecture_iff_progression`); a prime factor `≥ 5` is open | days for the rest |
| Conway, Kurtz–Simon | Generalized Collatz maps are undecidable; the "for all n" version is Π⁰₂-complete | 1972†; TAMC 2007† | No (the "conway" barrier theorems don't mention it) | months |
| Yolcu–Aaronson–Heule | Collatz as termination of a string rewriting system; weakened variants proved by SAT | CADE-28 (2021)† | Equivalence on marked words `▷w◁` (`collatzConjecture_iff_terminates`, `RewritingSystem.lean`); all-strings form and certificates open (STRUCT-005A) | days for Lemma 3.16; certificates checkable |

Claimed proofs and disproofs since 2023, none valid:
- The July 2026 Lean "disproof" (xrchz/CollatzLean) exploited a Lean kernel bug (#14576), fixed in
  4.32.2.
- Several Zenodo, arXiv and fee-charging-journal "proofs" put the real content in axioms or are
  unreviewed.

Track B certificates should carry an explicit witness checked by evaluation, and should also pass an
independent checker (lean4lean or nanoda), not just the axiom audit.

## 3. Existing formalizations elsewhere

Much more than our first survey found. A sweep on 2026-11-29 (GitHub, ProofAtlas, ccchallenge.org)
turned up Lean versions of most results in section 2, nearly all written by AI agents in 2026 and
almost none independently checked. ccchallenge.org tracks 17 Collatz papers with Lean
formalizations, one of them audited. Every entry, with commit and status, is in
`frontier/PRIOR_WORK.toml`. The short version:

| Result | Outside Lean work | Caveat |
|---|---|---|
| Tao 2022, log density | gotrevor/tao-collatz; ProofAtlas (about 124k lines) | ProofAtlas predates the kernel fix |
| Tao, natural density | ProofAtlas (Mazur) | not peer reviewed |
| Terras/Everett, Korec, Monks, Bernstein–Lagarias | visvirial, marsgwar, lechmazur | |
| Krasikov–Lagarias type bounds | msharpe248 claims x^0.8676 | old toolchain, unverified |
| Positive lower density reaching 1 | AxiomMath/CollatzPositiveDensity: fraction 1/2^2^2^163 | builds, standard axioms, statement matched; comparator not rerun. Bridge: `reach_density_of_axiomPositiveDensity` (every `x^c`, `c < 1`) |
| Eliahou length bounds | tangentstorm (17,087,915 `T`-steps given 2^40), visvirial (492,531; matches 190,537 odd steps + 301,994 halvings, so Collatz steps) | |
| m-cycles | hamsade (m ≤ 91), Norfleet (m ≤ 82, found the Hercher flaw), Marshall (≤ 111), Abd0r (≤ 122) | all assume Barina's range; unreviewed |
| Verified range | largest kernel-checked about 7.3·10^9 (visvirial) | Barina's 2^71 has no certificate |
| Statement | google-deepmind/formal-conjectures | matched: `collatzConjecture_iff_formalConjectures` (on copies of Mathlib `Even`, `Nat.iterate`) |

Lean before 4.32.2 has a kernel soundness bug (lean4#14576) that a fake disproof used, so anything
pinned to an older toolchain is rebuilt before we trust it. Our job here is to vet, reconcile and
import (direction IMPORT), not to rewrite.

## 4. What this repo has proved

From the 2026-11-28 audit. `Challenge.lean` states the conjecture correctly, and both disproof bridges
are sound.

Results that hold as claimed:
- the Syracuse affine and cycle equations;
- the reduction of a cycle to its minimal odd element;
- the Terras parity-vector bijection and density 1;
- Korec with a power-saving rate;
- sound residue-class descent certificates (`dropsWithin_sound`);
- a kernel-checked range of `2^28`, giving cycle length ≥ 40,328 Collatz steps
  (`collatzCycle_length_ge_40328`, no hypotheses);
- with Barina's range as a named hypothesis, cycle length ≥ 186,265,759,595 Collatz steps
  (`collatzCycle_length_ge_of_barina`);
- the continued-fraction elimination machinery.

Partial or conditional:

| Node | Lean proves | Missing |
|---|---|---|
| KNOWN-002 | No 1-cycle with `k ≤ 10,781,273` odd steps; none at all from `PolyGapBound 172 58` | importing that bound, proved as `gap_all59` in LIB-MMUSSON (DIOPH-003) |
| KNOWN-004 | Tao's statement from a hypothesis that restates it for Syracuse orbits | the import (IMPORT-001, IMPORT-004) |
| PROVE-B1 | Lower bounds on the odd-step count of m-cycles | an upper bound from a Diophantine bound |
| STRUCT-003 | Monks for differences `2^e·3^f` | differences with a prime factor `≥ 5` |

The searches (DISPROVE-002/003) ran far below what is already excluded (`n ≤ 10^10` vs `2^71`;
small `K` vs the Lean m-circuit bounds) and are closed.

Also:
- The 48 `barrier*` theorems combine cycles of other maps with numeric facts. They don't show any
  argument fails on a barrier, so they shouldn't count as results.
- The "Chernoff tightness" theorem bounds this particular method, not the exceptional set.
- `NontrivialCycleCert.returns` cannot be checked by evaluation for a real cycle (more than 40,328
  Collatz steps): `decide` fails at about 111 steps, `decide +kernel` at 4,000 to 10,000
  (`docs/KERNEL_LIMITS.md`). `Collatz/Disprove/FastCert.lean` (DISPROVE-004) replaces it for
  emitted certificates.

## 5. Directions

Each direction lists its first claimable nodes, each sized as one PR.

### D1. Scale the verified range (retired 2026-11-29)

We built a kernel range checker and proved every `n < 2^28` drops (cycle length at least 40,328
Collatz steps).
That was the end of it: Barina has checked every `n < 2^71` off-kernel, and the kernel is about a
million times slower, so no kernel run will come close. Theorems that need a range now take
Barina's as a cited hypothesis (`frontier/PRIOR_WORK.toml`), and the effort moves to D2. The
generic "range `B` gives cycle length `L(B)`" theorem (RANGE-003) is in
`Collatz/Known/BarinaCycleBounds.lean`: with Barina's range as a hypothesis, every non-trivial cycle
has at least 186,265,759,595 Collatz steps (72,057,431,991 odd steps and 114,208,327,604 halvings,
so 114,208,327,604 `T`-steps).

### D2. Prove the Diophantine bound (makes Steiner and Simons unconditional)

Discharging `hBaker` turns the existing reductions into the first formal proofs of Steiner (no
1-cycles) and Simons (no 2-cycles). The full Baker theory is too large. Effective irrationality measures
for `log 3 / log 2` (Rhin; later Wu–Wang)† use Padé approximants and integral estimates. That is hard,
but standard analysis, and would need Mathlib.

- D2.1 Find the weakest bound of the `hBaker` shape that closes Steiner given the current range, and
  state it as a single named hypothesis.
- D2.2 Survey which published irrationality measure is easiest to formalize, and get its exact
  statement and proof outline from the paper.
- D2.3 Formalize it (multi-month; Mathlib).

### D3. Structure and reformulations (shared library, cheap to start)

- D3.1 Done: `Challenge.lean` is equivalent to the formal-conjectures statement.
- D3.2 Done: the besimelagh lemmas are covered; exact step counts for `4m + 1` and `16m + 3` are in
  `ExplicitDescent.lean`.
- D3.3 Monks: the conjecture holds iff it holds on any fixed arithmetic progression. Done for
  differences `2^e·3^f`; a prime factor `≥ 5` is open.
- D3.4 Bernstein's inverse mod `2^k`: done (`BernsteinInverse.lean`). The `ℤ_[2]` form needs Mathlib.
- D3.5 The Yolcu–Aaronson–Heule rewriting-system equivalence: done on marked words
  (`RewritingSystem.lean`). Their SAT-found certificates for the weakened systems need the
  all-strings form first (STRUCT-005A).

### D4. Density line

Terras and Korec are done. The exceptional set for finite stopping time is `O(N^(1082/1139))`
(about `N^0.9499561`, `RationalChernoff.lean`, weight at `s = 21/43`), within `6e-7` of
`H_2(log_3 2) ≈ 0.9499555`, where any single-horizon count stops (PROVE-A1, board TERRAS-EXP).
- D4.1 Krasikov–Lagarias `x^0.84`: an LP certificate, large but checkable; first a lower exponent such
  as Krasikov's `3/7`†.
- D4.2 After importing Tao's proof: natural-density or explicit-rate strengthenings.

### D5. Track B, recast

No counterexample is in reach: none below `2^71`, no m-cycle with `m ≤ 91`. Work here is about
constraints any counterexample must satisfy, which feed D2.
- D5.1 Done: `Collatz/Disprove/FastCert.lean`, `K`-step table lookups via the Terras congruence law,
  split into per-declaration segments for long cycles.
- D5.2 Independent-checker CI job: lean4lean or nanoda over the Disprove tree.
- D5.3 Rerun Hercher's computation with `2^71` to see whether `m ≤ 92+` follows. This is computation, not
  Lean, but possibly a small new result.
- D5.4 Two more certificate checks (DISPROVE-007). Done: `Collatz/Disprove/RunCert.lean`, one kernel
  round per run of odd or even steps, and `Collatz/Disprove/VecCert.lean`, the divisibility
  `(2^S - 3^k) | parityOffset v` on the halving vector, with `HasNontrivialCycle` proved equivalent
  to some vector passing. A block repeated `r` times cannot shorten a cycle certificate: if `r`
  copies of `v` pass then `v` passes (`vecCycleCheck_of_repeatVec`, DISPROVE-008). Open only for
  non-cycle orbit segments: a block repeated `r` times in `O(log r)` steps.

### Cleanup

- Done: the 48 `barrier*` theorems were removed (CLEAN-001); some docstrings still use "Barrier N Separation" wording.
- Check the † figures (CLEAN-002).
