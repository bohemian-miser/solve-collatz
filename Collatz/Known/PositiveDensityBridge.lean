/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Core.StatementBridge

/-!
# Bridge to the AxiomMath positive-density theorem (`IMPORT-005`)

`AxiomMath/CollatzPositiveDensity` (commit `c2e1f71`, Apache-2.0, Lean 4.35.0-rc2 with Mathlib)
proves, in `Challenge/Basic.lean`,

* `collatz n = if n % 2 = 0 then n / 2 else 3 * n + 1`,
* `ReachWithin f target n steps := ∃ r ≤ steps, f^[r] n = target`,
* `positive_density_collatz_reaches_one (N : ℕ) : ⌊collatzDensity * N⌋₊ ≤`
  `#{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊}`,
  with `collatzDensity = 1 / 2 ^ 2 ^ 2 ^ 163 : ℚ`.

Their `collatz` is our `collatzStep` word for word, and `f^[r]` has the defining equations of
`Statements.natIterate`, so `ReachWithin collatz 1 n s` implies `∃ t, collatzIter t n = 1`
(`reachWithin_collatzIter`). For `D > 0`, `⌊(1 / D : ℚ) * N⌋₊ = N / D`, and a `Finset` of
naturals is a duplicate-free list. Dropping the step bound, their theorem therefore implies
`PositiveFractionReachesOne (2 ^ 2 ^ 2 ^ 163)`, which this file names `AxiomPositiveDensity`
and uses as a cited hypothesis: the floor and `Real.log` steps need Mathlib and are not
checked here.

* `reach_density_of_positiveFraction`: any positive fraction `1 / D` gives the
  `REACH-DENSITY` board statement for every exponent `p / q < 1`.
* `reach_density_of_axiomPositiveDensity`: the same from `AxiomPositiveDensity`.
* `collatzConjecture_of_reach_density_one`: the board statement with `p = q` is the
  conjecture itself (`0` never reaches `1`, so `S` must be all of `1, ..., x`). A positive
  density result reaches every `c < 1`, never `c = 1`.
-/

@[expose] public section

namespace SolveCollatz

open Statements

/-- The AxiomMath `collatz` map, copied from their `Challenge/Basic.lean`. -/
def axiomCollatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The AxiomMath `collatz` map is `collatzStep`. -/
theorem axiomCollatz_eq (n : Nat) : axiomCollatz n = collatzStep n := rfl

/-- AxiomMath's `ReachWithin`, on the copied `Nat.iterate`: some `r ≤ steps` has
`f^[r] n = target`. -/
def AxiomReachWithin (f : Nat → Nat) (target n steps : Nat) : Prop :=
  ∃ r, r ≤ steps ∧ natIterate f r n = target

/-- Reaching `1` within any step bound under `axiomCollatz` means reaching `1` under
`collatzIter`. -/
theorem reachWithin_collatzIter {n steps : Nat} (h : AxiomReachWithin axiomCollatz 1 n steps) :
    ∃ t, collatzIter t n = 1 := by
  obtain ⟨r, -, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [← iter_eq_collatzIter axiomCollatz (natIterate axiomCollatz) axiomCollatz_eq
    (fun _ => rfl) (fun _ _ => rfl)]
  exact hr

/-- **A positive fraction `1 / D` of all `n` reaches `1`:** for every `N` there are at least
`N / D` distinct `n < N` whose orbit reaches `1`. -/
def PositiveFractionReachesOne (D : Nat) : Prop :=
  ∀ N, ∃ S : List Nat, S.Nodup ∧ (∀ n ∈ S, n < N ∧ ∃ t, collatzIter t n = 1) ∧
    N / D ≤ S.length

/-- **AxiomMath (2026), cited hypothesis:** at least `N / 2^(2^(2^163))` of the `n < N` reach
`1`. This is `positive_density_collatz_reaches_one` of `AxiomMath/CollatzPositiveDensity` at
`c2e1f71` with the step bound dropped (see the module docstring for the translation). -/
def AxiomPositiveDensity : Prop :=
  PositiveFractionReachesOne (2 ^ 2 ^ 2 ^ 163)

/-- If `x ≤ E * m`, `E^q ≤ x`, `1 ≤ x`, `0 < E` and `p < q`, then `x^p ≤ m^q`. -/
theorem pow_le_pow_of_le_mul {x m E p q : Nat} (hxm : x ≤ E * m) (hEx : E ^ q ≤ x)
    (hx : 1 ≤ x) (hE : 0 < E) (hpq : p < q) : x ^ p ≤ m ^ q := by
  have hq : q = (q - 1) + 1 := by omega
  have hp : x ^ p ≤ x ^ (q - 1) := Nat.pow_le_pow_right hx (by omega)
  have hxq : x ^ q ≤ E ^ q * m ^ q := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hxm q
  have hmul : E ^ q * x ^ (q - 1) ≤ E ^ q * m ^ q := by
    calc E ^ q * x ^ (q - 1) ≤ x * x ^ (q - 1) := Nat.mul_le_mul_right _ hEx
      _ = x ^ q := by rw [hq, Nat.pow_succ, Nat.mul_comm]; simp
      _ ≤ E ^ q * m ^ q := hxq
  exact Nat.le_trans hp (Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hE))

/-- If `D ≤ x` and `0 < D`, then `x ≤ (2 * D) * ((x + 1) / D)`. -/
theorem le_two_mul_mul_div {x D : Nat} (hD : 0 < D) (hDx : D ≤ x) :
    x ≤ (2 * D) * ((x + 1) / D) := by
  have hm : 1 ≤ (x + 1) / D := (Nat.le_div_iff_mul_le hD).2 (by omega)
  have hlt : x + 1 < D * ((x + 1) / D + 1) := Nat.lt_mul_div_succ (x + 1) hD
  have hle : D ≤ D * ((x + 1) / D) := Nat.le_mul_of_pos_right D hm
  rw [Nat.mul_succ] at hlt
  rw [Nat.mul_assoc]
  omega

/-- **Positive fraction gives every exponent below `1`:** if a fraction `1 / D` of all `n`
reaches `1`, then for every `p < q` there is `x₀` such that each `x ≥ x₀` has a duplicate-free
list of at least `x^(p/q)` numbers `n ≤ x` reaching `1` (the `REACH-DENSITY` board shape). -/
theorem reach_density_of_positiveFraction {D p q : Nat} (hD : 0 < D) (hpq : p < q)
    (h : PositiveFractionReachesOne D) : ∃ x₀, ∀ x ≥ x₀, ∃ S : List Nat, S.Nodup ∧
      (∀ n ∈ S, n ≤ x ∧ ∃ t, collatzIter t n = 1) ∧ x ^ p ≤ S.length ^ q := by
  have hE : 0 < 2 * D := by omega
  have hDE : D ≤ (2 * D) ^ q :=
    Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (2 * D))
  refine ⟨(2 * D) ^ q, fun x hx => ?_⟩
  obtain ⟨S, hnd, hS, hlen⟩ := h (x + 1)
  refine ⟨S, hnd, fun n hn => ⟨by have := (hS n hn).1; omega, (hS n hn).2⟩, ?_⟩
  have hxm := le_two_mul_mul_div hD (Nat.le_trans hDE hx)
  exact Nat.le_trans (pow_le_pow_of_le_mul hxm hx (by omega) hE hpq)
    (Nat.pow_le_pow_left hlen q)

/-- **`REACH-DENSITY` from AxiomMath:** under `AxiomPositiveDensity`, the board statement holds
for every exponent `p / q < 1`. -/
theorem reach_density_of_axiomPositiveDensity {p q : Nat} (hpq : p < q)
    (h : AxiomPositiveDensity) : ∃ x₀, ∀ x ≥ x₀, ∃ S : List Nat, S.Nodup ∧
      (∀ n ∈ S, n ≤ x ∧ ∃ t, collatzIter t n = 1) ∧ x ^ p ≤ S.length ^ q :=
  reach_density_of_positiveFraction (Nat.two_pow_pos _) hpq h

/-- `0` never reaches `1`. -/
theorem collatzIter_zero_ne_one (t : Nat) : collatzIter t 0 ≠ 1 := by
  induction t with
  | zero => decide
  | succ t ih => exact ih

/-- A duplicate-free list of `x` numbers in `1, ..., x` contains each of them. -/
theorem mem_of_nodup_of_length {S : List Nat} {x n : Nat} (hnd : S.Nodup)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ x) (hlen : x ≤ S.length) (hn1 : 1 ≤ n) (hnx : n ≤ x) :
    n ∈ S := by
  apply Classical.byContradiction
  intro hnS
  have hsub : S ⊆ (List.range' 1 x).erase n := by
    intro m hm
    have hne : m ≠ n := fun h => hnS (h ▸ hm)
    refine (List.mem_erase_of_ne hne).2 (List.mem_range'_1.2 ?_)
    have := hS m hm
    omega
  have hmem : n ∈ List.range' 1 x := List.mem_range'_1.2 (by omega)
  have hl := hnd.length_le_of_subset hsub
  rw [List.length_erase_of_mem hmem, List.length_range'] at hl
  omega

/-- **The board at `c = 1` is the conjecture:** the `REACH-DENSITY` statement with `p = q > 0`
implies `CollatzConjecture`, so no density result can reach the value `1` on that board. -/
theorem collatzConjecture_of_reach_density_one {q : Nat} (hq : 0 < q)
    (h : ∃ x₀, ∀ x ≥ x₀, ∃ S : List Nat, S.Nodup ∧
      (∀ n ∈ S, n ≤ x ∧ ∃ t, collatzIter t n = 1) ∧ x ^ q ≤ S.length ^ q) :
    CollatzConjecture := by
  intro n hn
  obtain ⟨x₀, hx₀⟩ := h
  obtain ⟨S, hnd, hS, hlen⟩ := hx₀ (max x₀ n) (Nat.le_max_left _ _)
  have hlen' : max x₀ n ≤ S.length := (Nat.pow_le_pow_iff_left (by omega)).1 hlen
  have hpos : ∀ m ∈ S, 1 ≤ m ∧ m ≤ max x₀ n := by
    intro m hm
    obtain ⟨hmx, t, ht⟩ := hS m hm
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hmx⟩
    exact collatzIter_zero_ne_one t (h0 ▸ ht)
  exact (hS n (mem_of_nodup_of_length hnd hpos hlen' hn (Nat.le_max_right _ _))).2

/-- **`POSDENS-CONST` at `k = 163`, given the cited AxiomMath theorem:** for every `N`, at least
`N / 2^(2^(2^163))` distinct `n < N` reach `1` under `collatzIter`. This is the board's statement
with `N₀ = 0`; it lowers nothing, and records the first checked value of the board. -/
theorem posdens_163 (h : AxiomPositiveDensity) : ∃ N₀, ∀ N ≥ N₀, ∃ S : List Nat, S.Nodup ∧
    (∀ n ∈ S, n < N ∧ ∃ t, collatzIter t n = 1) ∧ N / 2 ^ (2 ^ (2 ^ 163)) ≤ S.length :=
  ⟨0, fun N _ => h N⟩

end SolveCollatz
