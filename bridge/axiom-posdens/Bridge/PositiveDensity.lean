/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CollatzPosDens.Main.Main
public import Collatz.Known.PositiveDensityBridge

/-!
# `BRIDGE-003` (`IMPORT-005`): `AxiomMath/CollatzPositiveDensity` → `AxiomPositiveDensity`

This isolated Mathlib sub-package imports both:
* `CollatzPosDens.Main.Main` from `AxiomMath/CollatzPositiveDensity` (`c2e1f71`, Lean 4.35.0-rc2),
  which proves `positive_density_collatz_reaches_one`;
* `Collatz.Known.PositiveDensityBridge` from the pure-core `solve-collatz` library (via
  `SolveCollatzCore`), which defines `SolveCollatz.AxiomPositiveDensity` and derives
  `reach_density_of_positiveFraction` and `posdens_163`.

Combining them in a single Lean 4.35.0-rc2 kernel discharges `AxiomPositiveDensity`
unconditionally with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), without
ever unfolding `2 ^ 2 ^ 2 ^ 163`.
-/

@[expose] public section

namespace SolveCollatz.Bridge

/-- Mathlib's `Monoid.toNPow` on `ℕ` agrees with core Lean's `instPowNat`, proved generically for
any `a b : ℕ` so rewriting never triggers kernel evaluation of `2 ^ 2 ^ 2 ^ 163`. -/
theorem mathlib_pow_eq_instPowNat (a b : ℕ) :
    @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@NPow.toPow ℕ (@Monoid.toNPow ℕ Nat.instMonoid))) a b =
      @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) a b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [pow_succ, ih]

/-- Positivity of core Lean's `instPowNat` power, proved generically without evaluating the base or
exponent. -/
theorem instPowNat_pos {a b : ℕ} (ha : 0 < a) :
    0 < @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) a b := by
  rw [← mathlib_pow_eq_instPowNat]
  exact Nat.pow_pos ha

/-- Symbolic rewrite equating `1 / (a : ℚ) ^ (b ^ (c ^ d))` (Mathlib `^`) with
`1 / ((a ^ b ^ c ^ d : ℕ) : ℚ)` (core `instPowNat`), proved for arbitrary `a b c d : ℕ` so
instantiating at `(2, 2, 2, 163)` never reduces `2 ^ 2 ^ 2 ^ 163`. -/
theorem tower_rat_cast_eq (a b c d : ℕ) :
    (1 : ℚ) / (a : ℚ) ^
      (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@NPow.toPow ℕ (@Monoid.toNPow ℕ Nat.instMonoid))) b
        (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@NPow.toPow ℕ (@Monoid.toNPow ℕ Nat.instMonoid))) c d)) =
      1 / ((@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) a
        (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) b
          (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) c d)) : ℕ) : ℚ) := by
  rw [← mathlib_pow_eq_instPowNat c d,
      ← mathlib_pow_eq_instPowNat b _,
      ← mathlib_pow_eq_instPowNat a _,
      Nat.cast_pow]

/-- Symbolic rewrite equating a 4-level tower elaborated with Mathlib's `Monoid.toNPow` to the
same tower elaborated with core Lean's `instPowNat`. -/
theorem tower_nat_eq (a b c d : ℕ) :
    @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@NPow.toPow ℕ (@Monoid.toNPow ℕ Nat.instMonoid))) a
      (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@NPow.toPow ℕ (@Monoid.toNPow ℕ Nat.instMonoid))) b
        (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@NPow.toPow ℕ (@Monoid.toNPow ℕ Nat.instMonoid))) c d)) =
      @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) a
        (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) b
          (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) c d)) := by
  rw [mathlib_pow_eq_instPowNat c d, mathlib_pow_eq_instPowNat b _, mathlib_pow_eq_instPowNat a _]

/-- For any positive natural `D`, `⌊(1 / (D : ℚ)) * (N : ℚ)⌋₊ = N / D`. -/
theorem natFloor_one_div_mul_eq_div {D N : ℕ} (hD : 0 < D) :
    ⌊(1 / (D : ℚ)) * (N : ℚ)⌋₊ = N / D := by
  have hD' : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  rw [one_div, Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_inv_mul_iff₀ hD']
    exact_mod_cast Nat.mul_div_le N D
  · rw [inv_mul_lt_iff₀ hD']
    exact_mod_cast Nat.lt_mul_div_succ N hD

/-- `CollatzPosDens`'s `collatz` map is definitionally `SolveCollatz.collatzStep`. -/
theorem collatz_eq_collatzStep (n : ℕ) : collatz n = SolveCollatz.collatzStep n := rfl

/-- Reaching `1` under `ReachWithin collatz 1 n steps` implies reaching `1` under
`SolveCollatz.collatzIter`. -/
theorem reachWithin_to_collatzIter {n steps : ℕ}
    (h : ReachWithin collatz 1 n steps) : ∃ t, SolveCollatz.collatzIter t n = 1 := by
  obtain ⟨r, -, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [← SolveCollatz.Statements.iter_eq_collatzIter collatz (fun k m => collatz^[k] m)
    collatz_eq_collatzStep (fun _ => rfl) (fun k m => Function.iterate_succ_apply collatz k m)]
  exact hr

/-- Generic conversion from a `Finset` floor density lower bound with denominator `D > 0` to
`SolveCollatz.PositiveFractionReachesOne D`. -/
theorem positiveFraction_of_floor_card {D : ℕ} (hD : 0 < D)
    (hcol : ∀ N : ℕ, ⌊(1 / (D : ℚ)) * (N : ℚ)⌋₊ ≤
      ((Finset.range N).filter (fun n => ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊)).card) :
    SolveCollatz.PositiveFractionReachesOne D := by
  intro N
  have hpos := hcol N
  rw [natFloor_one_div_mul_eq_div hD] at hpos
  let A : Finset ℕ :=
    (Finset.range N).filter (fun n => ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊)
  refine ⟨A.toList, A.nodup_toList, ?_, ?_⟩
  · intro n hn
    have hnA : n ∈ A := Finset.mem_toList.mp hn
    simp only [A, Finset.mem_filter, Finset.mem_range] at hnA
    exact ⟨hnA.1, reachWithin_to_collatzIter hnA.2⟩
  · rw [Finset.length_toList]
    exact hpos

/-- **`BRIDGE-003` (`IMPORT-005` unconditional discharge):** `AxiomMath/CollatzPositiveDensity`'s
`positive_density_collatz_reaches_one` proves `SolveCollatz.AxiomPositiveDensity`. -/
theorem bridge_axiomPositiveDensity : SolveCollatz.AxiomPositiveDensity := by
  apply positiveFraction_of_floor_card (@instPowNat_pos 2 _ (by decide))
  intro N
  have hcast : ((2 : ℕ) : ℚ) = (2 : ℚ) := Nat.cast_ofNat
  rw [← tower_rat_cast_eq 2 2 2 163, hcast]
  exact positive_density_collatz_reaches_one N

/-- **Unconditional `REACH-DENSITY` (zero hypotheses):** for every `p < q`, there exists `x₀` such
that every `x ≥ x₀` has a duplicate-free list of at least `x^(p/q)` numbers `n ≤ x` reaching `1`
under `SolveCollatz.collatzIter`. -/
theorem bridge_reach_density {p q : Nat} (hpq : p < q) :
    ∃ x₀, ∀ x ≥ x₀, ∃ S : List Nat, S.Nodup ∧
      (∀ n ∈ S, n ≤ x ∧ ∃ t, SolveCollatz.collatzIter t n = 1) ∧ x ^ p ≤ S.length ^ q :=
  SolveCollatz.reach_density_of_positiveFraction (@instPowNat_pos 2 _ (by decide)) hpq
    bridge_axiomPositiveDensity

/-- **Unconditional `POSDENS-CONST` at `k = 163`:** for every `N`, at least
`N / 2^(2^(2^163))` distinct `n < N` reach `1` under `SolveCollatz.collatzIter`. -/
theorem bridge_posdens_163 :
    ∃ N₀, ∀ N ≥ N₀, ∃ S : List Nat, S.Nodup ∧
      (∀ n ∈ S, n < N ∧ ∃ t, SolveCollatz.collatzIter t n = 1) ∧
      N / 2 ^ (2 ^ (2 ^ 163)) ≤ S.length := by
  obtain ⟨N₀, hN₀⟩ := SolveCollatz.posdens_163 bridge_axiomPositiveDensity
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨S, hnd, hS, hlen⟩ := hN₀ N hN
  refine ⟨S, hnd, hS, ?_⟩
  rw [tower_nat_eq 2 2 2 163]
  exact hlen

end SolveCollatz.Bridge
