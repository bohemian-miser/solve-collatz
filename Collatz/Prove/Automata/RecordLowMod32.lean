/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.CycleLengthBounds
public import Collatz.Prove.Automata.ExplicitDescent

/-!
# Cycle Minimum Residue Classes Modulo `32` (`SIEVE-001`)

Proves in pure Lean 4 core (zero Mathlib) that every integer `n > 1` whose Collatz orbit never
drops below `n` (in particular, the minimum element of any non-trivial Collatz or Syracuse cycle)
must satisfy `n % 32 ∈ {7, 15, 27, 31}`:
- Even `n` drops in `1` step (`n / 2 < n`).
- `4 * m + 1` (`m ≥ 1`) drops in `3` steps (`3 * m + 1`, reused from `ExplicitDescent`).
- `16 * m + 3` drops in `6` steps (`9 * m + 2`, reused from `ExplicitDescent`).
- `32 * m + 11` drops in `8` steps (`27 * m + 10`), and `32 * m + 23` drops in `8` steps
  (`27 * m + 20`).

Includes clean bridges to `SyracuseCycle` (`CycleLengthBounds`) and frozen
`Challenge.HasNontrivialCycle`.
-/

@[expose] public section

namespace SolveCollatz

/-- `collatzStep` on an even number halves it. -/
private theorem collatzStep_of_even {n : Nat} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  simp [collatzStep, h]

/-- `collatzStep` on an odd number gives `3 * n + 1`. -/
private theorem collatzStep_of_odd {n : Nat} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  simp [collatzStep, h]

/-- Eight Collatz steps take `32 * m + 11` to `27 * m + 10`
(parities odd, even, odd, even, even, odd, even, even). -/
theorem collatzIter_eight_32_mul_add_11 (m : Nat) :
    collatzIter 8 (32 * m + 11) = 27 * m + 10 := by
  have h1 : collatzStep (32 * m + 11) = 96 * m + 34 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h2 : collatzStep (96 * m + 34) = 48 * m + 17 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h3 : collatzStep (48 * m + 17) = 144 * m + 52 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h4 : collatzStep (144 * m + 52) = 72 * m + 26 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h5 : collatzStep (72 * m + 26) = 36 * m + 13 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h6 : collatzStep (36 * m + 13) = 108 * m + 40 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h7 : collatzStep (108 * m + 40) = 54 * m + 20 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h8 : collatzStep (54 * m + 20) = 27 * m + 10 := by
    rw [collatzStep_of_even (by omega)]; omega
  simp only [collatzIter, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Every `32 * m + 11` drops strictly below itself after `8` Collatz steps. -/
theorem collatzIter_eight_32_mul_add_11_lt (m : Nat) :
    collatzIter 8 (32 * m + 11) < 32 * m + 11 := by
  rw [collatzIter_eight_32_mul_add_11]; omega

/-- Eight Collatz steps take `32 * m + 23` to `27 * m + 20`
(parities odd, even, odd, even, odd, even, even, even). -/
theorem collatzIter_eight_32_mul_add_23 (m : Nat) :
    collatzIter 8 (32 * m + 23) = 27 * m + 20 := by
  have h1 : collatzStep (32 * m + 23) = 96 * m + 70 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h2 : collatzStep (96 * m + 70) = 48 * m + 35 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h3 : collatzStep (48 * m + 35) = 144 * m + 106 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h4 : collatzStep (144 * m + 106) = 72 * m + 53 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h5 : collatzStep (72 * m + 53) = 216 * m + 160 := by
    rw [collatzStep_of_odd (by omega)]; omega
  have h6 : collatzStep (216 * m + 160) = 108 * m + 80 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h7 : collatzStep (108 * m + 80) = 54 * m + 40 := by
    rw [collatzStep_of_even (by omega)]; omega
  have h8 : collatzStep (54 * m + 40) = 27 * m + 20 := by
    rw [collatzStep_of_even (by omega)]; omega
  simp only [collatzIter, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Every `32 * m + 23` drops strictly below itself after `8` Collatz steps. -/
theorem collatzIter_eight_32_mul_add_23_lt (m : Nat) :
    collatzIter 8 (32 * m + 23) < 32 * m + 23 := by
  rw [collatzIter_eight_32_mul_add_23]; omega

/-- **Cycle Minimum Residue Filter (`SIEVE-001`):** every integer `n > 1` whose Collatz orbit
remains `≥ n` at all steps satisfies `n % 32 ∈ {7, 15, 27, 31}`. -/
theorem record_low_mod32 (n : Nat) (h1 : 1 < n) (hmin : ∀ j, n ≤ collatzIter j n) :
    n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by
  by_cases heven : n % 2 = 0
  · have hstep : collatzIter 1 n = n / 2 := by simp [collatzIter, collatzStep_of_even heven]
    have hle := hmin 1
    rw [hstep] at hle
    omega
  · by_cases h4 : n % 4 = 1
    · have hdecomp : n = 4 * (n / 4) + 1 := by omega
      have hlt := collatzIter_three_four_mul_add_one_lt (m := n / 4) (by omega)
      rw [← hdecomp] at hlt
      exact absurd (hmin 3) (Nat.not_le_of_lt hlt)
    · by_cases h16 : n % 16 = 3
      · have hdecomp : n = 16 * (n / 16) + 3 := by omega
        have hlt := collatzIter_six_sixteen_mul_add_three_lt (n / 16)
        rw [← hdecomp] at hlt
        exact absurd (hmin 6) (Nat.not_le_of_lt hlt)
      · by_cases h32_11 : n % 32 = 11
        · have hdecomp : n = 32 * (n / 32) + 11 := by omega
          have hlt := collatzIter_eight_32_mul_add_11_lt (n / 32)
          rw [← hdecomp] at hlt
          exact absurd (hmin 8) (Nat.not_le_of_lt hlt)
        · by_cases h32_23 : n % 32 = 23
          · have hdecomp : n = 32 * (n / 32) + 23 := by omega
            have hlt := collatzIter_eight_32_mul_add_23_lt (n / 32)
            rw [← hdecomp] at hlt
            exact absurd (hmin 8) (Nat.not_le_of_lt hlt)
          · omega

/-- Along any `SyracuseCycle`, `C.n_min` is also the minimum over all standard `collatzIter`
steps, including intermediate halvings. -/
theorem syracuseCycle_n_min_le_collatzIter (C : SyracuseCycle) (j : Nat) :
    C.n_min ≤ collatzIter j C.n_min := by
  have hbound : ∀ m t : Nat, t < syracuseTime m C.n_min → C.n_min ≤ collatzIter t C.n_min := by
    intro m
    induction m with
    | zero => intro t ht; simp [syracuseTime, syracuseTotalVal] at ht
    | succ m ih =>
      intro t ht
      by_cases hlt : t < syracuseTime m C.n_min
      · exact ih t hlt
      · by_cases heq : t = syracuseTime m C.n_min
        · subst heq
          change C.n_min ≤ collatzIter (syracuseTotalVal m C.n_min + m) C.n_min
          rw [collatzIter_eq_syracuseIter m C.odd]
          exact C.min_le m
        · have hlo : syracuseTime m C.n_min < t := by omega
          rcases collatzIter_between_syracuseTime C.odd hlo ht with ⟨r, hr, hval⟩
          rw [hval, ← syracuseIter_succ_right]
          have hmin' := C.min_le (m + 1)
          have hpow : 1 ≤ 2 ^ (syracuseVal (syracuseIter m C.n_min) - r) := Nat.two_pow_pos _
          exact Nat.le_trans hmin' (Nat.le_mul_of_pos_right _ hpow)
  exact hbound (j + 1) j (by simp only [syracuseTime]; omega)

/-- **Syracuse Cycle Bridge (`SIEVE-001`):** the minimum element `C.n_min` of any
`SyracuseCycle` satisfies `C.n_min % 32 ∈ {7, 15, 27, 31}`. -/
theorem syracuseCycle_n_min_mod32 (C : SyracuseCycle) :
    C.n_min % 32 = 7 ∨ C.n_min % 32 = 15 ∨ C.n_min % 32 = 27 ∨ C.n_min % 32 = 31 :=
  record_low_mod32 C.n_min C.one_lt (syracuseCycle_n_min_le_collatzIter C)

/-- **Frozen Challenge Bridge (`SIEVE-001`):** every `HasNontrivialCycle` witness yields a
minimal cycle element `n > 1` with `n % 32 ∈ {7, 15, 27, 31}`. -/
theorem nontrivialCycle_min_mod32 (h : HasNontrivialCycle) :
    ∃ n k : Nat, 1 < n ∧ 0 < k ∧ collatzIter k n = n ∧ (∀ j : Nat, n ≤ collatzIter j n) ∧
      (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) := by
  rcases h with ⟨n₀, k, hn₀, hk, hcyc, hne⟩
  rcases minCycleWitness hn₀ hk hcyc hne with ⟨n_min, h1, _, hcyc', hmin⟩
  exact ⟨n_min, k, h1, hk, hcyc', hmin, record_low_mod32 n_min h1 hmin⟩

end SolveCollatz

end
