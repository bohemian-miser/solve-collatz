# Research map

What is known about the Collatz conjecture, what this repo has formalized, and where work can go next.
Read this before claiming a node in `frontier/FRONTIER.toml`.

Bibliographic details (journal, volume, pages) in the literature table were checked on 2026-11-29 against
Crossref and J. C. Lagarias's annotated bibliography (arXiv:math/0309224). Not checked: the numeric
bounds credited to Steiner and Simons in the "Formalized here?" column, and which irrationality measure
Section D2 should cite. Steiner (1977) and Conway (1972) were confirmed only through Lagarias's bibliography.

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
Layer 1 (`Challenge.lean` + `Collatz/`) keeps both inputs as explicit hypotheses (outside the
retired-but-verified `2^28` baseline), while Layer 2 (`bridge/`) discharges the Diophantine bounds
against Mathlib formalizations:

| Input | Literature | This repo (Layer 1 pure core / Layer 2 `bridge/`) |
|---|---|---|
| Verified range | `2^71` (Barina 2025) | Layer 1: retired-but-verified `2^28` baseline (`Collatz/Known/Range/S22..S27`, `Range.finiteStoppingTime_lt_two_pow_28`); `2^68` or `2^71` enter as named hypotheses |
| Diophantine bound | Baker / Rhin-type bounds, explicit constants (not checked, see CLEAN-002 note) | Layer 1: hypothesis `hBaker` / `PolyGapBound`. Layer 2: `PolyGapBound 172 58` **PROVED** unconditionally via `Collatz.gap_all59` (`bridge/mmusson/`), and `m ≤ 91` via Padé approximants given `hBarina` (`bridge/hamsade/`) |

Density results (Terras, Korec, Tao) are a separate line. They show the set of exceptions is thin but
cannot rule out a single cycle or divergent orbit, which would form a density-zero set. Every proof also
has to use something specific to 3, because `5n+1` has non-trivial cycles and Conway showed that
generalized Collatz maps are undecidable.

## 2. Literature

| Result | Statement | Reference | Formalized here? | Effort to formalize |
|---|---|---|---|---|
| Terras, Everett | Density 1 of n with finite stopping time | Acta Arith. 30 (1976); Adv. Math. 25 (1977) | Yes (`terras_hasNaturalDensityOne`) | done |
| Krasikov–Lagarias | `#{n ≤ x : n reaches 1} ≥ x^0.84` | Acta Arith. 109 (2003) 237–258 | Layer 1: `x^(2/9)` (`reach_density_2_9`); Layer 2 (`bridge/axiom-posdens/`): every `x^c` (`c < 1`) asymptotically (`REACH-DENSITY` closed); explicit small `x₀ ≤ 10^12` at `3/7` open (`DENS-001`) | months; LP certificate for `0.84` |
| Korec | Almost all n drop below `n^c` for every `c > log_4 3` | Math. Slovaca 44 (1994) 85–89 | Yes, with a power-saving rate (`korec_general_power_saving`) | done |
| Tao | Almost all orbits (log density) get below any `f(n) → ∞` | Forum Math. Pi 10 (2022) | **Yes (Layer 2 bridge, PROVED):** `gotrevor/tao-collatz` (`907302e`) vetted and bridged unconditionally in `bridge/tao/Bridge/Tao.lean` (`BRIDGE-004`, `KNOWN-004`); Layer 1 `Collatz/` stays Mathlib-free | done (Layer 2) |
| Steiner | No non-trivial 1-cycle | Proc. 7th Manitoba Conf. Numerical Math. and Computing (1977), Congr. Numer. XX (1978) 553–559 | Layer 1: `k ≤ 10,781,273` odd steps and reduction to `PolyGapBound 172 58`. **Layer 2 (PROVED):** unconditional via `bridge/mmusson/Bridge/Dioph003.lean` (`bridge_no_nontrivial_oneCircuit`, `KNOWN-002`/`DIOPH-003`) | done (Layer 2) |
| Simons | No 2-cycle | Math. Comp. 74 (2005) 1565–1572 | Layer 1: `k₁+k₂ > 64,497,106` odd steps and reduction to `PolyGapBound 172 58`. **Layer 2 (PROVED):** unconditional via `bridge/mmusson/Bridge/Dioph003.lean` (`bridge_no_nontrivial_twoCircuit`, `DIOPH-003`) | done (Layer 2) |
| Simons–de Weger | No m-cycle for `m ≤ 68` (`m ≤ 75` in the 2010 preprint v1.44, deweger.net) | Acta Arith. 117 (2005) 51–70 | Layer 1: lower bounds on length (`> 14,935` odd steps for `m ≤ 68`); subsumed in Layer 2 by `bridge/hamsade/` (`m ≤ 91` given `hBarina`) | done (Layer 2, given `hBarina`) |
| Hercher | No m-cycle for `m ≤ 91` | J. Integer Seq. 26 (2023) 23.3.5, arXiv:2201.00406 | **Yes (Layer 2 bridge, PROVED given `hBarina`):** `bridge/hamsade/Bridge/MCycles.lean` (`bridge_no_m_cycles_le_91`, `BRIDGE-002`); Layer 1 `Collatz/` stays Mathlib-free | done (Layer 2, given `hBarina`); `m > 91` open |
| Eliahou | With range `2^40`, cycle length ≥ 17,087,915 `T`-steps | Discrete Math. 118 (1993) 45–56 | Same method: kernel range `2^28` gives ≥ 40,328 Collatz steps (24,727 `T`-steps), no hypotheses; cited range `2^68` gives ≥ 186,265,759,595 Collatz steps (114,208,327,604 `T`-steps) | done |
| Barina | Every `n < 2^71` reaches 1 | J. Supercomputing 81 (2025) | `n < 2^28` in the kernel (`Range/S22..S27`, retired baseline); `2^71` as a named hypothesis | `2^71` is not realistic in the kernel |
| Angeltveit | Faster verification algorithm (2^N to 2^(N+1) in under 2× the time) | arXiv:2602.10466 (2026) | No | algorithmic |
| Monks | Collatz holds iff it holds on any arithmetic progression | Proc. AMS 134 (2006) 2861–2872 | Yes, every difference `d > 0` (`collatzConjecture_iff_progression_of_pos`, `MonksGeneral.lean`) | done |
| Yolcu–Aaronson–Heule | Collatz as termination of a string rewriting system; weakened variants proved by SAT | CADE-28 (2021), LNCS 12699, 468–484; extended in J. Autom. Reason. 67 (2023) | Equivalence on marked words `▷w◁` (`collatzConjecture_iff_terminates`, `RewritingSystem.lean`); all-strings system, the easy half of Lemma 3.16 and an affine certificate for the system without `t◁ → 2◁` (`RewritingCert.lean`); a 2×2 matrix certificate for the system without `f1 → 0t` (`RewritingMatrixCert.lean`); hard half of Lemma 3.16 and the other nine systems open (STRUCT-005A) | days for Lemma 3.16; certificates checkable |
| Lagarias, Bernstein | Map on `ℤ_2` is conjugate to the shift; explicit inverse | Lagarias, Monthly 92 (1985) 3–23; Bernstein, Proc. AMS 121 (1994) 405–408 (the conjugacy map is Bernstein–Lagarias, Canad. J. Math. 48 (1996) 1154–1169) | Finite form at every level `2^k` (`BernsteinInverse.lean`); in `ℤ_2`, rational periodic points only (`universal_twoAdic_periodicPoint`) | weeks to months; needs Mathlib `ℤ_[2]` |
| Conway, Kurtz–Simon | Generalized Collatz maps are undecidable; the "for all n" version is Π⁰₂-complete | Conway, Proc. 1972 Number Theory Conf. (Boulder) 49–52; Kurtz–Simon, TAMC 2007, LNCS 4484, 542–553 | No (the "conway" barrier theorems don't mention it) | months |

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
| Tao 2022, log density | gotrevor/tao-collatz (`95a7172` / `907302e`); ProofAtlas (about 124k lines) | ProofAtlas predates the kernel fix; `gotrevor` `95a7172` (`v4.33.1`) built/audited in run `46227524255` and `907302e` (`v4.36.0`) is vetted and **PROVED** in `bridge/tao/Bridge/Tao.lean` (`BRIDGE-004`, `KNOWN-004`): `hasLogDensityOne_iff_almostAllPos`, `bridge_taoAlmostBounded`, and `bridge_tao_quantitative_orbitMinLe` in `SolveCollatz.logExceptionalNum` / `harmonicSumNum` (zero external `logProb` leak). |
| Tao, natural density | ProofAtlas (Mazur) | not peer reviewed |
| Terras/Everett, Korec, Monks, Bernstein–Lagarias | visvirial, marsgwar, lechmazur | visvirial has Monks for every difference and the `ℤ_2` conjugacy (IMPORT-003) |
| Krasikov–Lagarias type bounds | msharpe248 claims x^0.8676; visvirial proves Krasikov's 3/7 and 303/625 | msharpe248: old toolchain, unverified; visvirial: Mathlib, built by its own CI |
| Positive lower density reaching 1 | AxiomMath/CollatzPositiveDensity: fraction 1/2^2^2^163 | **PROVED** in `bridge/axiom-posdens/Bridge/PositiveDensity.lean` (`BRIDGE-003`: `bridge_axiomPositiveDensity`, `bridge_reach_density`, `bridge_posdens_163`); comparator/nanoda rerun remains in `IMPORT-005`. Exact `k = 163` source: `⌈log₂(4 + (317/200) · q_*)⌉ = 163` (`PhQstarPower.lean`, `PhTowerConstantExp.lean`), driven by `q_* = ⌈1668728 · (101/100)^{9853}⌉` (`Qstar.lean`, `Nstar.lean`) needed to overcome `log₂ B_F(b) ≈ 88.12` at `a_mx(b) - 1/2 = 0.95` (`PhTailMainStart.lean`); `b₀ = 16544` (`Scales.lean`) imposes an unconditional `k ≥ 15` floor inside the current `2^{5·3^{q_*}}` seed-tower architecture, so tuning `N_*` alone cannot reach `k ≤ 6` (`POSDENS-CONST`). |
| Eliahou length bounds | tangentstorm (17,087,915 `T`-steps given 2^40), visvirial (492,531; matches 190,537 odd steps + 301,994 halvings, so Collatz steps) | |
| m-cycles | hamsade (m ≤ 91), Alick (≤ 101), Marshall (≤ 111), Abd0r (≤ 122), Norfleet (m ≤ 82, found the Hercher flaw) | IMPORT-002: hamsade checked (2^71 only, Padé bound proved, Lean + nanoda + con-ron) and **PROVED** in `bridge/hamsade/Bridge/MCycles.lean` (`BRIDGE-002`: `bridge_no_m_cycles_le_91` via minimal-period `Nodup` projection `p ∣ mCircuitS cs` giving `∃ m₀ ≤ cs.length, IsMCycle m₀ n`). Alick checked but assumes `RhinBound`; Marshall (2^71 only, Gelfond bound) not yet built (`IMPORT-002` priority); Abd0r's 122 is C and Python, not Lean; Norfleet assumes the Simons–de Weger K bound; visvirial: none with m ≤ 68 below 64,497,107 odd steps (bounded form) |
| Verified range | largest kernel-checked about 7.3·10^9 (visvirial) | Barina's 2^71 has no certificate |
| Statement | google-deepmind/formal-conjectures | matched: `collatzConjecture_iff_formalConjectures` (on copies of Mathlib `Even`, `Nat.iterate`) |

Lean before 4.32.2 has a kernel soundness bug (lean4#14576) that a fake disproof used, so anything
pinned to an older toolchain is rebuilt before we trust it. Our job here is to vet, reconcile and
import (direction IMPORT), not to rewrite.

## 4. What this repo has proved

The repository separates results into **Layer 1** (`Challenge.lean` + `Collatz/`, 100% pure Lean 4
core, `v4.37.0-rc1`, zero Mathlib, `con-ron` checked for Track B) and **Layer 2** (`bridge/`,
isolated per-dependency Mathlib bridges compiling verbatim root files via `srcDir = "../.."` with
`Bridge.Audit` enforcing `[propext, Classical.choice, Quot.sound]` only).

Layer 1 (`Collatz/`, pure core) results that hold as claimed:
- the Syracuse affine and cycle equations;
- the reduction of a cycle to its minimal odd element;
- the Terras parity-vector bijection and density 1;
- Korec with a power-saving rate (`korec_general_power_saving`) and Chernoff `O(N^(1082/1139))`;
- sound residue-class descent certificates (`dropsWithin_sound`);
- a retired-but-verified `2^28` baseline (`Collatz/Known/Range/S22..S27`, `RANGE` retired 2026-11-29),
  giving cycle length ≥ 40,328 Collatz steps (`collatzCycle_length_ge_40328`, no hypotheses);
- with Barina's range as a named hypothesis, cycle length ≥ 186,265,759,595 Collatz steps
  (`collatzCycle_length_ge_of_barina`);
- the continued-fraction elimination machinery (`k ≤ 10,781,273` for 1-circuits; `PolyGapBound`
  and `SteinerGapBound` reductions).

Layer 2 (`bridge/`, Mathlib-backed, `Bridge.Audit` standard axioms only) results:
- **Unconditional Steiner 1-circuits & Simons 2-circuits (`KNOWN-002` / `DIOPH-003` / `BRIDGE-001`):**
  `bridge/mmusson/Bridge/Dioph003.lean` proves `bridge_polyGapBound_172_58` and
  `bridge_no_nontrivial_one_or_two_circuit` with zero hypotheses;
- **Hercher-type `m ≤ 91` cycles given `hBarina` (`BRIDGE-002`):** `bridge/hamsade/Bridge/MCycles.lean`
  proves `bridge_no_m_cycles_le_91` given Barina's `2^71` hypothesis;
- **Tao (2022) almost-bounded orbits & quantitative rate (`KNOWN-004` / `BRIDGE-004`):**
  `bridge/tao/Bridge/Tao.lean` proves `hasLogDensityOne_iff_almostAllPos`, `bridge_taoAlmostBounded`,
  and `bridge_tao_quantitative_orbitMinLe` unconditionally;
- **AxiomMath positive lower density (`BRIDGE-003`):** `bridge/axiom-posdens/Bridge/PositiveDensity.lean`
  proves `bridge_axiomPositiveDensity`, `bridge_reach_density` (every `x^c`, `c < 1`), and
  `bridge_posdens_163` unconditionally.

Remaining partial or conditional items (all Layer 2 status synced with `frontier/FRONTIER.toml`):

| Node | Layer 1 (Pure Core) | Layer 2 (`bridge/`) / Open remainder |
|---|---|---|
| `KNOWN-002` (`PROVED`) | `k ≤ 10,781,273` odd steps; full theorem conditional on `PolyGapBound 172 58` (Mathlib-free) | **PROVED** unconditionally in `bridge/mmusson/Bridge/Dioph003.lean` (`BRIDGE-001` / `DIOPH-003`) |
| `KNOWN-004` (`PROVED`) | Pure-core `TaoBridge.lean` (`TaoAlmostBoundedConjecture`; `TaoSyracuseDriftHypothesis` is vestigial scaffolding) | **PROVED** unconditionally in `bridge/tao/Bridge/Tao.lean` (`BRIDGE-004` / `IMPORT-004`) |
| `PROVE-B1` (`PARTIAL`) | Lower bounds on odd-step counts (`MCircuitLifted.lean`, `TwoCircuitConvergents.lean`) | `m ≤ 91` given `hBarina` **PROVED** in `bridge/hamsade/` (`BRIDGE-002`); `m > 91` (e.g. Marshall `m ≤ 111` in `IMPORT-002`) and pure-core Diophantine bounds remain open |

The searches (DISPROVE-002/003) ran far below what is already excluded (`n ≤ 10^10` vs `2^71`;
small `K` vs the Lean m-circuit bounds) and are closed.

Also:
- The earlier 48 `barrier*` theorems combined cycles of other maps with numeric facts without
  showing any argument fails on a barrier; they were removed in `CLEAN-001`.
- The "Chernoff tightness" theorem bounds this particular method, not the exceptional set.
- `NontrivialCycleCert.returns` cannot be checked by evaluation for a real cycle (more than 40,328
  Collatz steps): `decide` fails at about 111 steps, `decide +kernel` at 4,000 to 10,000
  (`docs/KERNEL_LIMITS.md`). `Collatz/Disprove/FastCert.lean` (DISPROVE-004) replaces it for
  emitted certificates.

## 5. Directions

Each direction lists its first claimable nodes, each sized as one PR.

### D1. Scale the verified range (retired 2026-11-29)

We built a kernel range checker and proved every `n < 2^28` drops (cycle length at least 40,328
Collatz steps; `Collatz/Known/Range/S22..S27` is a retired-but-verified `2^28` baseline).
That was the end of it: Barina has checked every `n < 2^71` off-kernel, and the kernel is about a
million times slower, so no kernel run will come close. Theorems that need a range now take
Barina's as a cited hypothesis (`frontier/PRIOR_WORK.toml`), and the effort moves to D2. The
generic "range `B` gives cycle length `L(B)`" theorem (RANGE-003) is in
`Collatz/Known/BarinaCycleBounds.lean`: with Barina's range as a hypothesis, every non-trivial cycle
has at least 186,265,759,595 Collatz steps (72,057,431,991 odd steps and 114,208,327,604 halvings,
so 114,208,327,604 `T`-steps).

### D2. Prove the Diophantine bound (Steiner/Simons closed in Layer 2; higher `m`-cycles open)

Layer 2 (`bridge/mmusson/Bridge/Dioph003.lean`, `DIOPH-003` / `BRIDGE-001`, `PROVED`) already
discharges `PolyGapBound 172 58` from `Collatz.gap_all59`, yielding unconditional proofs of Steiner
(no 1-cycles) and Simons (no 2-cycles), while `bridge/hamsade/Bridge/MCycles.lean` (`BRIDGE-002`,
`PROVED`) proves no `m`-cycles for `m ≤ 91` given `hBarina`. Remaining work in `CYCLES` / `D2`:
- `m > 91` (`PROVE-B1`, `MCYCLES` scoreboard, `IMPORT-002` prioritizing Marshall `m ≤ 111`,
  `DISPROVE-006` rerunning Hercher with `2^71`), or pure-core ports of effective irrationality
  measures for `log 3 / log 2` if desired without Mathlib.

### D3. Structure and reformulations (shared library, cheap to start)

- D3.1 Done: `Challenge.lean` is equivalent to the formal-conjectures statement.
- D3.2 Done: the besimelagh lemmas are covered; exact step counts for `4m + 1` and `16m + 3` are in
  `ExplicitDescent.lean`.
- D3.3 Monks: the conjecture holds iff it holds on any fixed arithmetic progression. Done for
  every difference (`collatzConjecture_iff_progression_of_pos`).
- D3.4 Bernstein's inverse mod `2^k`: done (`BernsteinInverse.lean`). The `ℤ_[2]` form needs Mathlib.
- D3.5 The Yolcu–Aaronson–Heule rewriting-system equivalence: done on marked words
  (`RewritingSystem.lean`). On all strings (`RewritingCert.lean`): termination implies the
  conjecture, and affine interpretations are checked by `decide`; the system without `t◁ → 2◁`
  terminates. `RewritingMatrixCert.lean` checks 2×2 matrix interpretations; the system without
  `f1 → 0t` terminates. Open: the converse half of Lemma 3.16 and certificates for the other nine
  weakened systems (STRUCT-005A).

### D4. Density line

Terras and Korec are done. The exceptional set for finite stopping time is `O(N^(1082/1139))`
(about `N^0.9499561`, `RationalChernoff.lean`, weight at `s = 21/43`), within `6e-7` of
`H_2(log_3 2) ≈ 0.9499555`, where any single-horizon count stops (`PROVE-A1`, board `TERRAS-EXP`).
- D4.1 Explicit small-threshold Krasikov (`DENS-001`): asymptotic `REACH-DENSITY` (every `x^c`,
  `c < 1`) is closed by `bridge/axiom-posdens/` (`BRIDGE-003`), so `DENS-001` is reframed around
  an **explicit small effective threshold `x₀ ≤ 10^12`** (where Krasikov `x^(3/7)` beats AxiomMath's
  `2^2^2^163`). Layer 1 proves `x^(2/9)` for `x ≥ 22^110` (`reach_density_2_9`,
  `ReachDensityElementary.lean`).
- D4.2 Tao (2022) is bridged unconditionally in `bridge/tao/` (`BRIDGE-004`, `KNOWN-004`); open
  follow-ups are natural-density or explicit-rate strengthenings (and `POSDENS-CONST` seed-lift
  improvements beating the `k ≥ 15` floor).

### D5. Track B, recast

No counterexample is in reach: none below `2^71`, no m-cycle with `m ≤ 91`. Work here is about
constraints any counterexample must satisfy, which feed D2.
- D5.1 Done: `Collatz/Disprove/FastCert.lean`, `K`-step table lookups via the Terras congruence law,
  split into per-declaration segments for long cycles.
- D5.2 Done (`DISPROVE-005`): `.github/workflows/independent-check.yml` (`scripts/independent_check.py`)
  exports Layer 1 `Challenge` + `Collatz.Disprove.*` and verifies with `con-ron` (`b7cdb73`).
- D5.3 Rerun Hercher's computation with `2^71` to see whether `m ≤ 92+` follows (`DISPROVE-006`).
  This is computation, not Lean, so any result is a cited claim until formalized.
- D5.4 Two more certificate checks (DISPROVE-007). Done: `Collatz/Disprove/RunCert.lean`, one kernel
  round per run of odd or even steps, and `Collatz/Disprove/VecCert.lean`, the divisibility
  `(2^S - 3^k) | parityOffset v` on the halving vector, with `HasNontrivialCycle` proved equivalent
  to some vector passing. A block repeated `r` times cannot shorten a cycle certificate: if `r`
  copies of `v` pass then `v` passes (`vecCycleCheck_of_repeatVec`, DISPROVE-008). For non-cycle
  orbit segments, `Collatz/Disprove/AffineCert.lean` checks a block repeated `r` times in
  `O(log r)` multiplications (`segCheck`, one divisibility test per segment).

### Bridge Sub-Package Architecture (`BRIDGE-001`..`BRIDGE-004`, Direction `IMPORT`)

External Mathlib formalizations span distinct `lean-toolchain` and `mathlib4` revisions
(`v4.34.0-rc2`, `v4.35.0`, `v4.35.0-rc2`, `v4.36.0`), so they cannot share one Lake manifest
without maintaining forks and breaking `lake exe cache get`. Instead, each bridged dependency lives
in an isolated `bridge/<pkg>/` sub-package:

- Layer 1 (`Challenge.lean` + `Collatz/`) remains **100% pure Lean 4 core** (`v4.37.0-rc1`, zero
  Mathlib) and all frozen root files remain untouched.
- Layer 2 (`bridge/<pkg>/`) pins the upstream repo's exact `lean-toolchain` and `mathlib4` commit
  (for prebuilt `.olean`s via `lake exe cache get` — never run `lake update`), exposes the needed
  pure-core slice directly via `SolveCollatzCore` (`srcDir = "../.."`, explicit disjoint `roots` —
  compiling the real root `.lean` files verbatim in the upstream kernel with zero copy-paste
  duplication), and runs `Bridge.Audit` (`Lean.collectAxioms` enforcing `[propext, Classical.choice,
  Quot.sound]` only), verified in CI by `.github/workflows/bridge-verify.yml` and
  `scripts/check_bridge_guards.py`.

Bridge status (`bridge/README.md`, **all four bridges PROVED**):
1. **`BRIDGE-001` (`DIOPH-003`, `KNOWN-002`, `IMPORT-006`, PROVED):** `bridge/mmusson/`
   (`mmusson/collatz` @ `f4f7e3d`, `v4.34.0-rc2`) discharges `PolyGapBound 172 58` from
   `Collatz.gap_all59`, proving unconditional 1- and 2-circuit non-existence.
2. **`BRIDGE-002` (PROVED):** `bridge/hamsade/` (`collatz-mcycles-lean` @ `7938ce2`, `v4.35.0`)
   proves `bridge_no_m_cycles_le_91` given `hBarina` (projecting through minimal period
   `p ∣ mCircuitS cs` for `Nodup`).
3. **`BRIDGE-003` (PROVED):** `bridge/axiom-posdens/` (`CollatzPositiveDensity` @ `c2e1f71`,
   `v4.35.0-rc2`) proves `bridge_axiomPositiveDensity`, `bridge_reach_density`, and
   `bridge_posdens_163` (`POSDENS-CONST` baseline `k = 163`, `REACH-DENSITY` closed).
4. **`BRIDGE-004` (`IMPORT-001`, `IMPORT-004`, `KNOWN-004`, PROVED):** `bridge/tao/`
   (`gotrevor/tao-collatz` @ `907302e`, `v4.36.0`) proves `hasLogDensityOne_iff_almostAllPos`,
   `bridge_taoAlmostBounded`, and `bridge_tao_quantitative_orbitMinLe` (`KNOWN-004` unconditional).

### Cleanup

- Done: the 48 `barrier*` theorems were removed (CLEAN-001); some docstrings still use "Barrier N Separation" wording.
- Done: bibliographic details checked (CLEAN-002); Steiner/Simons 1- and 2-circuits and the D2
  irrationality measure (`gap_all59`) are bridged unconditionally in `bridge/mmusson/` (`BRIDGE-001`).
