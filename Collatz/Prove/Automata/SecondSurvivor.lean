/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Prove.Automata.ExplicitDescent

/-!
# Second Non-Dropping Residue Family `-5 mod 2^j` (`SIEVE-002`)

Proves in pure Lean 4 core (zero Mathlib) that `2^j * b - 1` (`ExplicitDescent`) is not the
only residue family that survives the depth-`k` Terras sieve without dropping: the class
`-5 mod 2^j` (`n + 5 = 2^j * b`, `b > 0`, `2^j * b ≥ 8`) survives `3 * t ≤ j` compressed
steps, following the rational cycle `-5 → -7 → -10 → -5` (`2` odd steps in `3`, `9 > 8`):
- `terrasIter (3 * t) n + 5 = 9 ^ t * 2 ^ (j - 3 * t) * b`.
- `n < terrasIter i n` for every `1 ≤ i ≤ 3 * t`.
-/

@[expose] public section

namespace SolveCollatz

/-- Three compressed Terras steps from `n` with `n + 5 = 2^j * b` (`3 ≤ j`, `0 < b`) produce
`terrasIter 3 n + 5 = 2^(j - 3) * (9 * b)` and strictly exceed `n` at steps `1`, `2`, and `3`. -/
private theorem neg_five_three_steps (j b n : Nat) (hj : 3 ≤ j) (hb : 0 < b)
    (hn : n + 5 = 2 ^ j * b) :
    terrasIter 3 n + 5 = 2 ^ (j - 3) * (9 * b) ∧
      n < terrasIter 1 n ∧ n < terrasIter 2 n ∧ n < terrasIter 3 n := by
  have hpow : 2 ^ j = 8 * 2 ^ (j - 3) := by
    conv => lhs; rw [show j = 3 + (j - 3) by omega, Nat.pow_add]
  let m := 2 ^ (j - 3) * b
  have hm_pos : 1 ≤ m := Nat.mul_pos (Nat.two_pow_pos (j - 3)) hb
  have hn8 : n + 5 = 8 * m := by
    change n + 5 = 8 * (2 ^ (j - 3) * b)
    rw [← Nat.mul_assoc, ← hpow]
    exact hn
  have hs1 : terrasStep n = 12 * m - 7 := by
    rw [terrasStep_odd (by omega)]; omega
  have hs2 : terrasStep (terrasStep n) = 18 * m - 10 := by
    rw [hs1, terrasStep_odd (by omega)]; omega
  have hs3 : terrasStep (terrasStep (terrasStep n)) = 9 * m - 5 := by
    rw [hs2, terrasStep_even (by omega)]; omega
  have hiter3 : terrasIter 3 n = 9 * m - 5 := hs3
  have heq : terrasIter 3 n + 5 = 2 ^ (j - 3) * (9 * b) := by
    have hge5 : 5 ≤ 9 * m := by omega
    rw [hiter3, Nat.sub_add_cancel hge5]
    exact Nat.mul_left_comm 9 (2 ^ (j - 3)) b
  refine ⟨heq, ?_, ?_, ?_⟩
  · change n < terrasStep n; rw [hs1]; omega
  · change n < terrasStep (terrasStep n); rw [hs2]; omega
  · rw [hiter3]; omega

/-- **Second Non-Dropping Class (`SIEVE-002`):** any `n` with `n + 5 = 2^j * b` (`0 < b`,
`3 * t ≤ j`, `8 ≤ 2^j * b`) satisfies `terrasIter (3 * t) n + 5 = 9^t * 2^(j - 3 * t) * b`
and stays strictly above `n` for all `1 ≤ i ≤ 3 * t` compressed steps. -/
theorem terrasIter_neg_five (j b n t : Nat) (hn : n + 5 = 2 ^ j * b) (hb : 0 < b)
    (ht : 3 * t ≤ j) (h8 : 8 ≤ 2 ^ j * b) :
    terrasIter (3 * t) n + 5 = 9 ^ t * 2 ^ (j - 3 * t) * b ∧
      ∀ i, 1 ≤ i → i ≤ 3 * t → n < terrasIter i n := by
  induction t generalizing j b n with
  | zero =>
    have _ := h8
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_mul, terrasIter]
    exact ⟨hn, fun i hi1 hi0 => absurd (Nat.le_trans hi1 hi0) (by omega)⟩
  | succ t ih =>
    have hj : 3 ≤ j := by omega
    obtain ⟨h3_eq, h1_lt, h2_lt, h3_lt⟩ := neg_five_three_steps j b n hj hb hn
    have hm_pos : 1 ≤ 2 ^ (j - 3) * b := Nat.mul_pos (Nat.two_pow_pos (j - 3)) hb
    have h8' : 8 ≤ 2 ^ (j - 3) * (9 * b) := by
      rw [Nat.mul_left_comm (2 ^ (j - 3)) 9 b]; omega
    obtain ⟨ih_eq, ih_lt⟩ := ih (j - 3) (9 * b) (terrasIter 3 n) h3_eq (by omega) (by omega) h8'
    refine ⟨?_, fun i hi1 hit => ?_⟩
    · have hadd : terrasIter (3 * (t + 1)) n = terrasIter (3 * t) (terrasIter 3 n) := by
        rw [show 3 * (t + 1) = 3 + 3 * t by omega, ← terrasIter_add]
      rw [hadd, ih_eq, show j - 3 - 3 * t = j - 3 * (t + 1) by omega, Nat.pow_succ,
        Nat.mul_assoc (9 ^ t) _ (9 * b), Nat.mul_left_comm (2 ^ (j - 3 * (t + 1))) 9 b,
        ← Nat.mul_assoc (9 ^ t), ← Nat.mul_assoc (9 ^ t * 9)]
    · by_cases hi3 : i ≤ 3
      · rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
        · exact h1_lt
        · exact h2_lt
        · exact h3_lt
      · have hi_eq : i = 3 + (i - 3) := by omega
        rw [hi_eq, ← terrasIter_add 3 (i - 3) n]
        exact Nat.lt_trans h3_lt (ih_lt (i - 3) (by omega) (by omega))

/-- Quotient-parameterized closed form for `2^j * b - 5` after `3 * t ≤ j` compressed steps. -/
theorem terrasIter_two_pow_mul_sub_five (j b t : Nat) (hb : 0 < b) (ht : 3 * t ≤ j)
    (h8 : 8 ≤ 2 ^ j * b) :
    terrasIter (3 * t) (2 ^ j * b - 5) = 9 ^ t * 2 ^ (j - 3 * t) * b - 5 := by
  have h := (terrasIter_neg_five j b (2 ^ j * b - 5) t (by omega) hb ht h8).1
  omega

/-- For `0 < b`, `3 * t ≤ j`, and `8 ≤ 2^j * b`, the compressed orbit of `2^j * b - 5` remains
strictly above its start at every step `1 ≤ i ≤ 3 * t`. -/
theorem lt_terrasIter_two_pow_mul_sub_five {i j b t : Nat} (hb : 0 < b) (ht : 3 * t ≤ j)
    (h8 : 8 ≤ 2 ^ j * b) (hi : 1 ≤ i) (hit : i ≤ 3 * t) :
    2 ^ j * b - 5 < terrasIter i (2 ^ j * b - 5) :=
  (terrasIter_neg_five j b (2 ^ j * b - 5) t (by omega) hb ht h8).2 i hi hit

end SolveCollatz

end
