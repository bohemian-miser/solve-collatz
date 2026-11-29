/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.TerrasParity

/-!
# Exact Descent for `4m + 1`, `16m + 3` and the Classes `2^j b - 1` (`STRUCT-002`)

Ports the facts of `besimelagh/collatz-lean` (MIT, rev `b8015bf`) that the library did not
already state, using our `collatzIter` and `terrasIter`:
- `collatzIter 3 (4m + 1) = 3m + 1`, so `4m + 1` drops below itself in exactly 3 steps for
  `m ≥ 1`. `dropsWithin_sound_mod4` only gives some drop for `n ≥ 4`.
- `collatzIter 6 (16m + 3) = 9m + 2`, so `16m + 3` drops in exactly 6 steps for every `m`,
  including `n = 3`, which `dropsWithin_sound_mod16` (`n ≥ 16`) does not reach.
- `terrasIter j (2^j b - 1) = 3^j b - 1` and `2^j b - 1 < terrasIter i (2^j b - 1)` for
  `1 ≤ i ≤ j`: the parametrisation of `terras_all_odd_rising` by the quotient `b`.
-/

@[expose] public section

namespace SolveCollatz

/-! ### 1. Exact descent for `4m + 1` and `16m + 3` -/

/-- `collatzStep` on an even number halves it. -/
private theorem collatzStep_of_even {n : Nat} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  simp [collatzStep, h]

/-- `collatzStep` on an odd number gives `3n + 1`. -/
private theorem collatzStep_of_odd {n : Nat} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  simp [collatzStep, h]

/-- Three Collatz steps take `4m + 1` to `3m + 1` (odd, even, even). -/
theorem collatzIter_three_four_mul_add_one (m : Nat) :
    collatzIter 3 (4 * m + 1) = 3 * m + 1 := by
  have h1 : collatzStep (4 * m + 1) = 12 * m + 4 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h2 : collatzStep (12 * m + 4) = 6 * m + 2 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h3 : collatzStep (6 * m + 2) = 3 * m + 1 := by
    rw [collatzStep_of_even (by omega)]; omega
  simp only [collatzIter, h1, h2, h3]

/-- For `m ≥ 1`, `4m + 1` is below itself after exactly 3 Collatz steps. -/
theorem collatzIter_three_four_mul_add_one_lt {m : Nat} (hm : 1 ≤ m) :
    collatzIter 3 (4 * m + 1) < 4 * m + 1 := by
  rw [collatzIter_three_four_mul_add_one]; omega

/-- Six Collatz steps take `16m + 3` to `9m + 2` (parities odd, even, odd, even, even, even). -/
theorem collatzIter_six_sixteen_mul_add_three (m : Nat) :
    collatzIter 6 (16 * m + 3) = 9 * m + 2 := by
  have h1 : collatzStep (16 * m + 3) = 48 * m + 10 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h2 : collatzStep (48 * m + 10) = 24 * m + 5 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h3 : collatzStep (24 * m + 5) = 72 * m + 16 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h4 : collatzStep (72 * m + 16) = 36 * m + 8 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h5 : collatzStep (36 * m + 8) = 18 * m + 4 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h6 : collatzStep (18 * m + 4) = 9 * m + 2 := by
    rw [collatzStep_of_even (by omega)]; omega
  simp only [collatzIter, h1, h2, h3, h4, h5, h6]

/-- Every `16m + 3`, including `3` itself, is below itself after exactly 6 Collatz steps. -/
theorem collatzIter_six_sixteen_mul_add_three_lt (m : Nat) :
    collatzIter 6 (16 * m + 3) < 16 * m + 3 := by
  rw [collatzIter_six_sixteen_mul_add_three]; omega

/-! ### 2. The classes `2^j b - 1` -/

/-- For `b > 0`, `2^j b - 1` leaves remainder `2^j - 1` mod `2^j` and has quotient `b - 1`. -/
private theorem two_pow_mul_sub_one_mod_div (j : Nat) {b : Nat} (hb : 0 < b) :
    (2 ^ j * b - 1) % 2 ^ j = 2 ^ j - 1 ∧ (2 ^ j * b - 1) / 2 ^ j = b - 1 := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdecomp : 2 ^ j * b - 1 = (2 ^ j - 1) + 2 ^ j * (b - 1) := by
    have hb' : b = (b - 1) + 1 := by omega
    conv => lhs; rw [hb', Nat.mul_add, Nat.mul_one]
    omega
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
    Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

/-- `j` compressed steps take `2^j b - 1` (`b > 0`) to `3^j b - 1`: every step is odd. -/
theorem terrasIter_two_pow_mul_sub_one (j : Nat) {b : Nat} (hb : 0 < b) :
    terrasIter j (2 ^ j * b - 1) = 3 ^ j * b - 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [terrasIter]
  · obtain ⟨hmod, hdiv⟩ := two_pow_mul_sub_one_mod_div j hb
    rw [(terras_all_odd_rising hj hmod).2.1, hdiv, Nat.sub_add_cancel hb]

/-- For `b > 0` and `1 ≤ i ≤ j`, the compressed orbit of `2^j b - 1` is strictly above its
start after `i` steps, so no stopping time occurs within the first `j` compressed steps. -/
theorem lt_terrasIter_two_pow_mul_sub_one {i j b : Nat} (hb : 0 < b) (hi : 1 ≤ i)
    (hij : i ≤ j) : 2 ^ j * b - 1 < terrasIter i (2 ^ j * b - 1) :=
  (terras_all_odd_rising (Nat.le_trans hi hij) (two_pow_mul_sub_one_mod_div j hb).1).2.2 i hi hij

end SolveCollatz

end
