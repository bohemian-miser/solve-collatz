/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Prove.Diophantine.SteinerGapBound
public import Collatz.Prove.Diophantine.TwoCircuitConvergents

/-!
# A polynomial lower bound on `2 ^ L - 3 ^ k` closes 1- and 2-circuits (`DIOPH-002`)

`PolyGapBound c μ` says `2 ^ L ≤ 2 ^ c * k ^ μ * (2 ^ L - 3 ^ k)` whenever `0 < k` and
`3 ^ k < 2 ^ L`. It is the `Nat` form an effective irrationality measure of `log₂ 3` takes, and it
is stated word for word as `gap_all59` (with `c = 172`, `μ = 58`) in
`mmusson/collatz`, `papers-lean/irrationality-measure-log2-3/CycleLenPoly59.lean` (Mathlib,
Apache-2.0, entry `LIB-MMUSSON` in `frontier/PRIOR_WORK.toml`). There it is proved by combining
a certified continued-fraction gap `2 ^ L ≤ 2 ^ 170 * (2 ^ L - 3 ^ k)` for `k` below about
`3.15 * 10 ^ 50` (`FareyBig.lean`) with an explicit Hata/Rhin-type Padé measure
`|log 3 / log 2 - p / q| ≥ q ^ (-59)` for `q ≥ 2 ^ 167` (`PadeCheb.lean`).

This file proves, in core Lean, that any such bound with small enough `c` and `μ` gives the
hypotheses this library already reduces Steiner and Simons to:
* `SteinerGapBound 10781273` (`steinerGapBound_of_polyGapBound`), hence no non-trivial 1-circuit;
* the 2-circuit bound `16 * 3 ^ (3 * k) ≤ 4 ^ k * (2 ^ S - 3 ^ k) ^ 2` for `k > 64497106`
  (`twoCircuitBound_of_polyGapBound`), hence no non-trivial 2-circuit.

The only input is that `2 ^ c * k ^ μ` is tiny next to `2 ^ k` once `k > 2 ^ 23`: with
`j = log₂ k`, `k ^ μ < 2 ^ ((j + 1) * μ)` and `c + (j + 1) * μ ≤ 2 ^ j ≤ k`.
So `PolyGapBound 172 58` closes both families with no further computation; importing it is a
bridge from the Mathlib project (the pattern of `Collatz/Core/StatementBridge.lean`), not new
mathematics.
-/

@[expose] public section

namespace SolveCollatz

/-! ### 1. The hypothesis -/

/-- **Polynomial gap bound:** for every `k > 0` and `L` with `3 ^ k < 2 ^ L`,
`2 ^ L ≤ 2 ^ c * k ^ μ * (2 ^ L - 3 ^ k)`. An irrationality measure `μ + 1` of `log₂ 3` with an
explicit constant gives this form. -/
def PolyGapBound (c μ : Nat) : Prop :=
  ∀ k L : Nat, 0 < k → 3 ^ k < 2 ^ L → 2 ^ L ≤ 2 ^ c * k ^ μ * (2 ^ L - 3 ^ k)

/-! ### 2. `2 ^ c * k ^ μ` against `2 ^ k` -/

/-- If `a * (c + (J + 1) * μ) ≤ 2 ^ J`, the same holds with every `j ≥ J` in place of `J`. -/
theorem mul_add_succ_mul_le_two_pow {a c μ J : Nat} (hJ : a * (c + (J + 1) * μ) ≤ 2 ^ J) :
    ∀ j, J ≤ j → a * (c + (j + 1) * μ) ≤ 2 ^ j := by
  intro j hj
  induction j with
  | zero =>
    have : J = 0 := by omega
    subst this
    exact hJ
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [← h]
      exact hJ
    · have ih' := ih (by omega)
      have hμ : a * μ ≤ a * (c + (j + 1) * μ) :=
        Nat.mul_le_mul_left a (by rw [Nat.succ_mul]; omega)
      rw [Nat.pow_succ]
      have hsplit : a * (c + (j + 1 + 1) * μ) = a * (c + (j + 1) * μ) + a * μ := by
        rw [Nat.succ_mul (j + 1), ← Nat.add_assoc, Nat.mul_add]
      omega

/-- **`2 ^ c * k ^ μ ≤ 2 ^ (k / a)` for large `k`:** if `2 ^ J ≤ k` and
`a * (c + (J + 1) * μ) ≤ 2 ^ J`. With `j = log₂ k`, `k < 2 ^ (j + 1)` and
`a * (c + (j + 1) * μ) ≤ 2 ^ j ≤ k`. -/
theorem two_pow_mul_pow_le_two_pow_div {a c μ J k : Nat} (ha : 0 < a) (hk : 2 ^ J ≤ k)
    (hJ : a * (c + (J + 1) * μ) ≤ 2 ^ J) : 2 ^ c * k ^ μ ≤ 2 ^ (k / a) := by
  have hk0 : k ≠ 0 := by have := Nat.two_pow_pos J; omega
  have hlo : 2 ^ k.log2 ≤ k := Nat.log2_self_le hk0
  have hhi : k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
  have hJj : J ≤ k.log2 := by
    have h1 : 2 ^ J < 2 ^ (k.log2 + 1) := Nat.lt_of_le_of_lt hk hhi
    have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    omega
  have hj := mul_add_succ_mul_le_two_pow hJ k.log2 hJj
  have hdiv : c + (k.log2 + 1) * μ ≤ k / a :=
    (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; omega)
  have hpow : k ^ μ ≤ 2 ^ ((k.log2 + 1) * μ) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hhi) μ
  calc 2 ^ c * k ^ μ ≤ 2 ^ c * 2 ^ ((k.log2 + 1) * μ) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ (c + (k.log2 + 1) * μ) := (Nat.pow_add 2 c _).symm
    _ ≤ 2 ^ (k / a) := Nat.pow_le_pow_right (by decide) hdiv

/-- `3 ^ k * 2 ^ (k / 3) ≤ 4 ^ k`, from `27 * 2 ≤ 64`. -/
theorem three_pow_mul_two_pow_div_three_le (k : Nat) : 3 ^ k * 2 ^ (k / 3) ≤ 4 ^ k := by
  have hk : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  generalize k / 3 = q at hk
  generalize hr : k % 3 = r at hk
  subst hk
  have hblock : 3 ^ (3 * q) * 2 ^ q ≤ 4 ^ (3 * q) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) q
  have hrest : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) r
  have hsplit : 3 ^ (3 * q + r) * 2 ^ q = 3 ^ (3 * q) * 2 ^ q * 3 ^ r := by
    rw [Nat.pow_add, Nat.mul_right_comm]
  rw [hsplit, Nat.pow_add]
  exact Nat.mul_le_mul hblock hrest

/-! ### 3. The Steiner and Simons hypotheses from `PolyGapBound` -/

/-- **`PolyGapBound c μ` gives `SteinerGapBound 10781273`** when `c + 24 * μ ≤ 2 ^ 23`: for
`k > 10781273 ≥ 2 ^ 23`, `2 ^ S ≤ 2 ^ c * k ^ μ * d ≤ 2 ^ k * d ≤ 3 * 2 ^ k * d`. -/
theorem steinerGapBound_of_polyGapBound {c μ : Nat} (hcμ : c + 24 * μ ≤ 2 ^ 23)
    (hG : PolyGapBound c μ) : SteinerGapBound 10781273 := by
  intro k S hk hlo _
  have hgap := hG k S (by omega) hlo
  have hsmall : 2 ^ c * k ^ μ ≤ 2 ^ (k / 1) :=
    two_pow_mul_pow_le_two_pow_div (J := 23) (by decide) (Nat.le_trans (by decide) hk)
      (by omega)
  rw [Nat.div_one] at hsmall
  calc 2 ^ S ≤ 2 ^ c * k ^ μ * (2 ^ S - 3 ^ k) := hgap
    _ ≤ 2 ^ k * (2 ^ S - 3 ^ k) := Nat.mul_le_mul_right _ hsmall
    _ ≤ 3 * 2 ^ k * (2 ^ S - 3 ^ k) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

/-- **`PolyGapBound c μ` gives the 2-circuit hypothesis above `64497106`** when
`3 * (2 * c + 4 + 26 * (2 * μ)) ≤ 2 ^ 25`. With `X = 2 ^ c * k ^ μ`, `3 ^ k < 2 ^ S ≤ X * d`, so
`16 * 3 ^ (3 * k) ≤ 3 ^ k * (16 * X ^ 2) * d ^ 2`, and `16 * X ^ 2 ≤ 2 ^ (k / 3)` for
`k ≥ 2 ^ 25`, while `3 ^ k * 2 ^ (k / 3) ≤ 4 ^ k`. -/
theorem twoCircuitBound_of_polyGapBound {c μ : Nat}
    (hcμ : 3 * (2 * c + 4 + 26 * (2 * μ)) ≤ 2 ^ 25) (hG : PolyGapBound c μ) :
    ∀ k S : Nat, 64497106 < k → 3 ^ k < 2 ^ S →
      16 * 3 ^ (3 * k) ≤ 4 ^ k * (2 ^ S - 3 ^ k) ^ 2 := by
  intro k S hk hlo
  have hgap := hG k S (by omega) hlo
  generalize 2 ^ S - 3 ^ k = d at hgap
  have h3 : 3 ^ k ≤ 2 ^ c * k ^ μ * d := Nat.le_trans (Nat.le_of_lt hlo) hgap
  have hsmall : 2 ^ (2 * c + 4) * k ^ (2 * μ) ≤ 2 ^ (k / 3) :=
    two_pow_mul_pow_le_two_pow_div (J := 25) (by decide) (show 2 ^ 25 ≤ k by omega)
      (by omega)
  have hX : 16 * (2 ^ c * k ^ μ) ^ 2 = 2 ^ (2 * c + 4) * k ^ (2 * μ) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.pow_add, Nat.mul_comm c 2,
      Nat.mul_comm μ 2, show (2 : Nat) ^ 4 = 16 from rfl]
    ac_rfl
  have hsq : (3 ^ k) ^ 2 ≤ (2 ^ c * k ^ μ) ^ 2 * d ^ 2 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left h3 2
  calc 16 * 3 ^ (3 * k) = 3 ^ k * (16 * (3 ^ k) ^ 2) := by
        rw [Nat.mul_comm 3 k, Nat.pow_mul, Nat.pow_succ (3 ^ k) 2]
        ac_rfl
    _ ≤ 3 ^ k * (16 * ((2 ^ c * k ^ μ) ^ 2 * d ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsq)
    _ = 3 ^ k * (2 ^ (2 * c + 4) * k ^ (2 * μ)) * d ^ 2 := by
        rw [← hX]
        ac_rfl
    _ ≤ 3 ^ k * 2 ^ (k / 3) * d ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsmall)
    _ ≤ 4 ^ k * d ^ 2 := Nat.mul_le_mul_right _ (three_pow_mul_two_pow_div_three_le k)

/-! ### 4. No non-trivial 1- or 2-circuits from `PolyGapBound` -/

/-- **Steiner from a polynomial gap bound:** `PolyGapBound c μ` with `c + 24 * μ ≤ 2 ^ 23` rules
out every non-trivial 1-circuit. -/
theorem no_nontrivial_oneCircuit_of_polyGapBound {c μ : Nat} (hcμ : c + 24 * μ ≤ 2 ^ 23)
    (hG : PolyGapBound c μ) : ∀ n m e : Nat, 1 < n → ¬ IsOneCircuitCycle n m e :=
  no_nontrivial_oneCircuit_of_steinerGapBound_gt_10781273
    (steinerGapBound_of_polyGapBound hcμ hG)

/-- **Simons from a polynomial gap bound:** `PolyGapBound c μ` with
`3 * (2 * c + 4 + 26 * (2 * μ)) ≤ 2 ^ 25` rules out every non-trivial 2-circuit. -/
theorem no_nontrivial_twoCircuit_of_polyGapBound {c μ : Nat}
    (hcμ : 3 * (2 * c + 4 + 26 * (2 * μ)) ≤ 2 ^ 25) (hG : PolyGapBound c μ) :
    ∀ n k₁ e₁ k₂ e₂ : Nat, ¬ IsTwoCircuitCycle n k₁ e₁ k₂ e₂ :=
  no_nontrivial_twoCircuit_of_diophantine_bound_gt_64497106
    (twoCircuitBound_of_polyGapBound hcμ hG)

/-- **The `LIB-MMUSSON` instance:** `PolyGapBound 172 58` (the statement of `gap_all59` in
`mmusson/collatz`) rules out every non-trivial 1-circuit and every non-trivial 2-circuit. -/
theorem no_nontrivial_one_two_circuit_of_polyGapBound_172_58 (hG : PolyGapBound 172 58) :
    (∀ n m e : Nat, 1 < n → ¬ IsOneCircuitCycle n m e) ∧
      (∀ n k₁ e₁ k₂ e₂ : Nat, ¬ IsTwoCircuitCycle n k₁ e₁ k₂ e₂) :=
  ⟨no_nontrivial_oneCircuit_of_polyGapBound (by decide) hG,
    no_nontrivial_twoCircuit_of_polyGapBound (by decide) hG⟩

end SolveCollatz

end
