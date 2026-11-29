/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.SteinerConvergents

/-!
# A weaker Diophantine hypothesis that closes Steiner 1-circuits (`DIOPH-001`)

`no_nontrivial_oneCircuit_of_diophantine_bound_gt_10781273` rules out every non-trivial
1-circuit from `hBaker`: `2 ^ S ≤ 2 ^ k * (2 ^ S - 3 ^ k)` for `k > 10781273`, `3 ^ k < 2 ^ S`.
This file replaces it with `SteinerGapBound 10781273`, which is weaker in two ways: it is only
required inside the band `3 ^ k < 2 ^ S < 2 * 3 ^ k` (the only `S` a non-trivial 1-circuit can
have), and it carries an extra factor `3`: `2 ^ S ≤ 3 * 2 ^ k * (2 ^ S - 3 ^ k)`.

Write `k = m + 1`, `S = m + e`, `d = 2 ^ S - 3 ^ k`. The key identity is
`IsOneCircuitCycle.quotient`: `n + 1 = 2 ^ k * t` with `d * t = 2 ^ (S - k) - 1`. So `hBaker`
(that is, `2 ^ (S - k) ≤ d`) says exactly `t < 1`. The quotient `t` is odd, and `t = 1` (the start
`n = 2 ^ k - 1`) is impossible for `k ≥ 2` by a congruence modulo `3` or `4`
(`IsOneCircuitCycle.quotient_ne_one`). Hence `t ≥ 3`, and a bound with factor `3` suffices.

Notes for whoever closes `DIOPH-003`:
* The range bound `2 ^ 28 ≤ n` (`syracuseCycle_min_ge_two_pow_28`) adds nothing here: `n + 1` is
  already a multiple of `2 ^ k`, so `n ≥ 2 ^ k - 1`, far larger once `k > 28`.
* Larger factors need larger `t`. From `d * t = 2 ^ (S - k) - 1` one gets
  `t * 3 ^ k ≡ 1 (mod 2 ^ (S - k))`, so `t ≡ 1` or `3 (mod 8)` once `S - k ≥ 3`. Excluding
  `t = 3` as well would give factor `9`, but needs a lifting-the-exponent bound on the `2`-adic
  valuation of `3 ^ (k + 1) - 1`.
  Any fixed factor is cosmetic next to the irrationality measure itself.
* What an irrationality measure gives: suppose `|S - k * log₂ 3| ≥ c * k ^ (-μ)` whenever
  `3 ^ k < 2 ^ S`. With `δ = S - k * log₂ 3 ∈ (0, 1)`, `d = 3 ^ k * (2 ^ δ - 1) ≥ 3 ^ k * δ * ln 2`,
  and `2 ^ S < 2 * 3 ^ k` in the band, so `SteinerGapBound K₀` holds as soon as
  `2 ≤ 3 * 2 ^ k * c * ln 2 * k ^ (-μ)` for all `k > K₀`, i.e. `k ^ μ ≤ (3 ln 2 / 2) * c * 2 ^ k`.
  At `k = 10781274`, `log₂ k < 23.4`, so any measure with `23.4 * μ + log₂ (1 / c) + 1 < 10781274`
  (for example `μ ≤ 400000` and `c ≥ 2 ^ (-1000000)`) yields `SteinerGapBound 10781273` with no
  further computation. The open work is the measure itself, stated over `Nat` as a lower bound on
  `2 ^ S - 3 ^ k`.
-/

@[expose] public section

namespace SolveCollatz

/-! ### 1. Arithmetic helpers -/

/-- Even powers of `2` are `1` modulo `3`. -/
theorem two_pow_two_mul_mod_three (j : Nat) : 2 ^ (2 * j) % 3 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod]
  simp

/-- Odd powers of `3` are `3` modulo `4`. -/
theorem three_pow_two_mul_add_one_mod_four (j : Nat) : 3 ^ (2 * j + 1) % 4 = 3 := by
  rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod]
  simp

/-- For `1 ≤ m`, `2 ^ (m + 2) ≤ 3 ^ (m + 1)`. -/
theorem two_pow_add_two_le_three_pow {m : Nat} (hm : 1 ≤ m) : 2 ^ (m + 2) ≤ 3 ^ (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      decide
    · have := ih hpos
      rw [Nat.pow_succ 2 (m + 2), Nat.pow_succ 3 (m + 1)]
      omega

/-! ### 2. The quotient `t = (n + 1) / 2 ^ k` of a 1-circuit -/

/-- **Quotient of a 1-circuit:** `n + 1 = 2 ^ (m + 1) * t` with
`(2 ^ (m + e) - 3 ^ (m + 1)) * t = 2 ^ (e - 1) - 1`. -/
theorem IsOneCircuitCycle.quotient {n m e : Nat} (h : IsOneCircuitCycle n m e) :
    ∃ t, n + 1 = 2 ^ (m + 1) * t ∧
      (2 ^ (m + e) - 3 ^ (m + 1)) * t = 2 ^ (e - 1) - 1 := by
  obtain ⟨t, ht⟩ := steiner_two_pow_dvd_succ h
  refine ⟨t, ht, ?_⟩
  have he : 1 ≤ e := by have := h.two_le_e; omega
  have hs := steiner_cycle_succ_mul h
  rw [two_pow_add_sub_two_pow m he, ht] at hs
  have hs' : 2 ^ (m + 1) * ((2 ^ (m + e) - 3 ^ (m + 1)) * t) =
      2 ^ (m + 1) * (2 ^ (e - 1) - 1) := by
    rw [← hs]
    exact Nat.mul_left_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hs'

/-- The quotient of a 1-circuit is odd. -/
theorem IsOneCircuitCycle.quotient_odd {n m e t : Nat} (h : IsOneCircuitCycle n m e)
    (ht : (2 ^ (m + e) - 3 ^ (m + 1)) * t = 2 ^ (e - 1) - 1) : t % 2 = 1 := by
  have he : 2 ≤ e := h.two_le_e
  have hev : 2 ^ (e - 1) % 2 = 0 := two_pow_even (by omega)
  have hpos : 0 < 2 ^ (e - 1) := Nat.two_pow_pos _
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · obtain ⟨s, hs⟩ : 2 ∣ t := Nat.dvd_of_mod_eq_zero h0
    rw [hs, Nat.mul_left_comm] at ht
    generalize (2 ^ (m + e) - 3 ^ (m + 1)) * s = u at ht
    generalize 2 ^ (e - 1) = p at ht hev hpos
    omega
  · exact h1

/-- A 1-circuit with `k = m + 1 ≥ 2` odd steps does not start at `n = 2 ^ k - 1`: its quotient
is not `1`. With `t = 1` the cycle equation becomes `2 ^ S + 1 = 3 ^ k + 2 ^ (S - k)`, false
modulo `3` for even `k` and modulo `4` for odd `k`. -/
theorem IsOneCircuitCycle.quotient_ne_one {n m e : Nat} (h : IsOneCircuitCycle n m e)
    (hm : 1 ≤ m) (ht : (2 ^ (m + e) - 3 ^ (m + 1)) * 1 = 2 ^ (e - 1) - 1) : False := by
  have hlt := h.pow_lt
  have he : 2 ≤ e := h.two_le_e
  have hsplit : 2 ^ (m + e) = 2 ^ (m + 1) * 2 ^ (e - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hkey : 2 ^ (m + e) + 1 = 3 ^ (m + 1) + 2 ^ (e - 1) := by
    have hp : 0 < 2 ^ (e - 1) := Nat.two_pow_pos _
    omega
  obtain ⟨j, hj | hj⟩ : ∃ j, m + 1 = 2 * j ∨ m + 1 = 2 * j + 1 := ⟨(m + 1) / 2, by omega⟩
  · have h2 : 2 ^ (m + e) % 3 = 2 ^ (e - 1) % 3 := by
      rw [hsplit, Nat.mul_mod, hj, two_pow_two_mul_mod_three, Nat.one_mul, Nat.mod_mod]
    have h3 : 3 ^ (m + 1) % 3 = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod_left]
    omega
  · have he3 : 3 ≤ e := by
      by_cases he2 : e = 2
      · subst he2
        have := two_pow_add_two_le_three_pow hm
        omega
      · omega
    have h3 : 3 ^ (m + 1) % 4 = 3 := by rw [hj]; exact three_pow_two_mul_add_one_mod_four j
    have h4e : 2 ^ (e - 1) % 4 = 0 := by
      rw [show e - 1 = 2 + (e - 3) by omega, Nat.pow_add, Nat.mul_mod_right]
    have h4s : 2 ^ (m + e) % 4 = 0 := by
      rw [show m + e = 2 + (m + e - 2) by omega, Nat.pow_add, Nat.mul_mod_right]
    omega

/-- **The quotient of a 1-circuit with `k = m + 1 ≥ 2` is at least `3`.** -/
theorem IsOneCircuitCycle.three_le_quotient {n m e t : Nat} (h : IsOneCircuitCycle n m e)
    (hm : 1 ≤ m) (ht : (2 ^ (m + e) - 3 ^ (m + 1)) * t = 2 ^ (e - 1) - 1) : 3 ≤ t := by
  have hodd := h.quotient_odd ht
  by_cases h1 : t = 1
  · subst h1
    exact (h.quotient_ne_one hm ht).elim
  · omega

/-- Every 1-circuit with `k = m + 1 ≥ 2` satisfies the sharpened Steiner gap bound
`3 * 2 ^ k * (2 ^ S - 3 ^ k) < 2 ^ S` (compare `steiner_exp_gap_bound`, without the `3`). -/
theorem IsOneCircuitCycle.three_mul_gap_lt {n m e : Nat} (h : IsOneCircuitCycle n m e)
    (hm : 1 ≤ m) : 3 * 2 ^ (m + 1) * (2 ^ (m + e) - 3 ^ (m + 1)) < 2 ^ (m + e) := by
  obtain ⟨t, -, ht⟩ := h.quotient
  have h3 := h.three_le_quotient hm ht
  have he : 2 ≤ e := h.two_le_e
  have hsplit : 2 ^ (m + e) = 2 ^ (m + 1) * 2 ^ (e - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  generalize 2 ^ (m + e) - 3 ^ (m + 1) = D at ht ⊢
  have h3d : 3 * D ≤ D * t := by
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left D h3
  have hlt : 3 * D < 2 ^ (e - 1) := by
    have hp : 0 < 2 ^ (e - 1) := Nat.two_pow_pos _
    omega
  rw [hsplit, Nat.mul_comm 3, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos _)

/-! ### 3. The hypothesis and the reduction -/

/-- **`DIOPH-001` hypothesis:** above `K₀`, every `(k, S)` in the band `3 ^ k < 2 ^ S < 2 * 3 ^ k`
satisfies `2 ^ S ≤ 3 * 2 ^ k * (2 ^ S - 3 ^ k)`, i.e. `2 ^ S - 3 ^ k ≥ 2 ^ (S - k) / 3`. -/
def SteinerGapBound (K₀ : Nat) : Prop :=
  ∀ k S : Nat, K₀ < k → 3 ^ k < 2 ^ S → 2 ^ S < 2 * 3 ^ k →
    2 ^ S ≤ 3 * 2 ^ k * (2 ^ S - 3 ^ k)

/-- `SteinerGapBound` is implied by the earlier `hBaker` hypothesis, so it is weaker. -/
theorem steinerGapBound_of_hBaker {K₀ : Nat}
    (hBaker : ∀ k S : Nat, K₀ < k → 3 ^ k < 2 ^ S → 2 ^ S ≤ 2 ^ k * (2 ^ S - 3 ^ k)) :
    SteinerGapBound K₀ := by
  intro k S hk hlo _
  have h := hBaker k S hk hlo
  rw [Nat.mul_assoc]
  omega

/-- **Reduction:** `SteinerGapBound K₀` (for `1 ≤ K₀`) and the absence of non-trivial
1-circuits with `k ≤ K₀` rule out every non-trivial 1-circuit. -/
theorem no_nontrivial_oneCircuit_of_steinerGapBound (K₀ : Nat) (hK : 1 ≤ K₀)
    (hGap : SteinerGapBound K₀)
    (hFin : ∀ n m e : Nat, m + 1 ≤ K₀ → 1 < n → ¬ IsOneCircuitCycle n m e) :
    ∀ n m e : Nat, 1 < n → ¬ IsOneCircuitCycle n m e := by
  intro n m e hn hcyc
  by_cases hle : m + 1 ≤ K₀
  · exact hFin n m e hle hn hcyc
  · have hgt : K₀ < m + 1 := Nat.lt_of_not_ge hle
    have hlow := hGap (m + 1) (m + e) hgt hcyc.pow_lt
      (steiner_two_pow_lt_two_mul_three_pow hcyc hn)
    have hup := hcyc.three_mul_gap_lt (by omega)
    omega

/-- **Steiner 1-circuits from `SteinerGapBound 10781273`:** the weaker hypothesis, with the
kernel-checked elimination of `k ≤ 10781273`, rules out every non-trivial 1-circuit. -/
theorem no_nontrivial_oneCircuit_of_steinerGapBound_gt_10781273
    (hGap : SteinerGapBound 10781273) :
    ∀ n m e : Nat, 1 < n → ¬ IsOneCircuitCycle n m e :=
  no_nontrivial_oneCircuit_of_steinerGapBound 10781273 (by decide) hGap
    no_nontrivial_oneCircuit_le_10781273

end SolveCollatz

end
