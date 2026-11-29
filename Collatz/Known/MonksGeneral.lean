/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.MonksBlock
public import Collatz.Known.MonksBlockShift
public import Collatz.Known.MonksProgression

/-!
# Monks (2006) for every difference (`STRUCT-003B`)

K. M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture*,
Proc. Amer. Math. Soc. 134 (2006), 2861-2872: the conjecture holds iff it holds on the positive
members of any one progression `a + d * n` with `d > 0`
(`collatzConjecture_iff_progression_of_pos`). `MonksProgression.lean` did `d = 2^e * 3^f`;
this file adds the part `b` of `d` coprime to `6`.

Proof outline, for `d = 2^e * 3^f * b`.
* **Remove `2^e` and make the class a unit mod `3`.** By `progression_outputs`, a subclass of
  `a + d * n` is mapped by a fixed number of Collatz steps onto a whole progression
  `a1 + 3^F * b * n` with `a1 % 3 ≠ 0` and `F ≥ 1`. Images of numbers reaching `1` reach `1`,
  so the hypothesis passes to that progression (`collatzConjecture_of_progression_general`).
* **A block that fixes the class mod `3^F` and adds `12⁻¹` mod `b`.** The parity block
  `shiftBlock = monksBlock g ++ 0^p ++ 1^(g+1) ++ 0^k` has `2^len ≡ 3^ones ≡ 1 (mod b)` and
  offset `≡ 12⁻¹ (mod b)`, because the tail `0^p 1^(g+1) 0^k` has offset `≡ 0 (mod b)`. Its
  last `g + 1 ≥ F` odd steps and `k` halvings put the end point in the class `a1 mod 3^F`
  whatever the start (`terrasIter_shiftBlock_mod_three_pow`); `p` only fixes the length.
* **Forward, not backward.** Every `z` in one class mod `2^(len * b)` (large enough) follows `b`
  copies of the block. After `i` copies, `12 * T^(len i)(z) ≡ 12 z + i (mod b)`, so some
  `1 ≤ i ≤ b` lands in `a1 mod b`, and also in `a1 mod 3^F`: on the progression, so it reaches
  `1`, and so does `z` (`collatzConjecture_of_progression_three_pow_mul`). That class is a
  progression with difference `2^(len * b)`, so `collatzConjecture_of_progression` finishes.

visvirial/collatz-conjecture-lean (`Collatz/MonksArithProg.lean`) proves the general case with
Mathlib; this is an independent core-Lean proof that does not follow its route.
-/

@[expose] public section

namespace SolveCollatz

/-! ### 1. Arithmetic helpers -/

/-- **Cancelling a unit modulo `m`:** if `c` is coprime to `m` and `c * x ≡ c * y (mod m)`,
then `x ≡ y (mod m)`. -/
theorem mod_eq_of_mul_mod_eq {c x y m : Nat} (hc : Nat.Coprime c m)
    (h : c * x % m = c * y % m) : x % m = y % m := by
  rcases Nat.le_total x y with hxy | hxy
  · have hd : m ∣ c * (y - x) := by
      rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    obtain ⟨t, ht⟩ := hc.symm.dvd_of_dvd_mul_left hd
    rw [show y = x + m * t by omega, Nat.add_mul_mod_self_left]
  · have hd : m ∣ c * (x - y) := by
      rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    obtain ⟨t, ht⟩ := hc.symm.dvd_of_dvd_mul_left hd
    rw [show x = y + m * t by omega, Nat.add_mul_mod_self_left]

/-- **Chinese remainder, existence form:** if `x ≥ a` agrees with `a` modulo coprime `m` and
`n`, then `x = a + m * n * t` for some `t`. -/
theorem eq_add_mul_of_mod_eq_of_mod_eq {x a m n : Nat} (hcop : Nat.Coprime m n) (hle : a ≤ x)
    (hm : x % m = a % m) (hn : x % n = a % n) : ∃ t, x = a + m * n * t := by
  obtain ⟨t, ht⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hn))
  exact ⟨t, by omega⟩

/-- A number that is odd and not divisible by `3` is coprime to `6`. -/
theorem coprime_six_of_mod {b : Nat} (h2 : b % 2 = 1) (h3 : b % 3 ≠ 0) : Nat.Coprime 6 b := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  rcases (by omega : b % 6 = 1 ∨ b % 6 = 5) with h | h <;> rw [h] <;> decide

/-- **Splitting off `2` and `3`:** every `d > 0` is `2^e * 3^f * b` with `b > 0` coprime
to `6`. -/
theorem exists_two_three_mul_coprime_six (d : Nat) (hd : 0 < d) :
    ∃ e f b, d = 2 ^ e * 3 ^ f * b ∧ 0 < b ∧ Nat.Coprime 6 b := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h2 : d % 2 = 0
    · obtain ⟨e, f, b, hd', hb, h6⟩ := ih (d / 2) (by omega) (by omega)
      refine ⟨e + 1, f, b, ?_, hb, h6⟩
      rw [Nat.pow_succ]
      have : 2 ^ e * 2 * 3 ^ f * b = 2 * (2 ^ e * 3 ^ f * b) := by grind
      omega
    · by_cases h3 : d % 3 = 0
      · obtain ⟨e, f, b, hd', hb, h6⟩ := ih (d / 3) (by omega) (by omega)
        refine ⟨e, f + 1, b, ?_, hb, h6⟩
        rw [Nat.pow_succ]
        have : 2 ^ e * (3 ^ f * 3) * b = 3 * (2 ^ e * 3 ^ f * b) := by grind
        omega
      · exact ⟨0, 0, d, by simp, hd, coprime_six_of_mod (by omega) h3⟩

/-- `12` is coprime to every `b` coprime to `6`. -/
theorem coprime_twelve_of_coprime_six {b : Nat} (h6 : Nat.Coprime 6 b) : Nat.Coprime 12 b :=
  Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) h6) h6

/-- A Terras iterate is at least the start divided by `2^k`: `a * 2^k ≤ z` gives
`a ≤ T^k(z)`. -/
theorem le_terrasIter_of_mul_two_pow_le {a k z : Nat} (h : a * 2 ^ k ≤ z) :
    a ≤ terrasIter k z := by
  have haff := terrasIter_affine k z
  have h3 : z ≤ 3 ^ countOnes (terrasParityVec k z) * z :=
    Nat.le_mul_of_pos_left z (Nat.pow_pos (by decide))
  have : 2 ^ k * a ≤ 2 ^ k * terrasIter k z := by rw [Nat.mul_comm]; omega
  exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by decide))

/-! ### 2. Following repeated blocks -/

/-- **Splitting a repeated block:** if the first `|B| * j` Terras parities of `n` are `j` copies
of `B`, then each length-`|B|` segment of the orbit follows `B`. -/
theorem terrasParityVec_of_replicate {B : List Bool} {n : Nat} (j : Nat)
    (h : terrasParityVec (B.length * j) n = (List.replicate j B).flatten) :
    ∀ i, i < j → terrasParityVec B.length (terrasIter (B.length * i) n) = B := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    rw [Nat.mul_succ, terrasParityVec_add, List.replicate_succ', List.flatten_append,
      List.flatten_singleton] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [terrasParityVec_length, Nat.mul_comm])
    intro i hi
    rcases (by omega : i < j ∨ i = j) with hij | rfl
    · exact ih h1 i hij
    · exact h2

/-- `j` copies of `B` have length `|B| * j`. -/
theorem length_flatten_replicate (B : List Bool) (j : Nat) :
    ((List.replicate j B).flatten).length = B.length * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ', List.flatten_append, List.length_append, ih,
      List.flatten_singleton, Nat.mul_succ]

/-- **`j` copies of a shifting block:** if `2^|B| ≡ 3^(countOnes B) ≡ 1` and
`12 * bernsteinOffset B ≡ 1 (mod b)`, and the orbit of `n` follows `j` copies of `B`, then
`12 * T^(|B| j)(n) ≡ 12 * n + j (mod b)`. -/
theorem twelve_mul_terrasIter_block_pow {B : List Bool} {b n : Nat}
    (h2 : 2 ^ B.length % b = 1 % b) (h3 : 3 ^ countOnes B % b = 1 % b)
    (h12 : 12 * bernsteinOffset B % b = 1 % b) (j : Nat)
    (hv : ∀ i, i < j → terrasParityVec B.length (terrasIter (B.length * i) n) = B) :
    12 * terrasIter (B.length * j) n % b = (12 * n + j) % b := by
  induction j with
  | zero => simp [terrasIter]
  | succ j ih =>
    have hprev := ih (fun i hi => hv i (by omega))
    have hT := terrasIter_mod_of_parityVec (hv j (by omega)) h2 h3
    have hone : 12 * terrasIter B.length (terrasIter (B.length * j) n) % b =
        (12 * terrasIter (B.length * j) n + 1) % b := by
      rw [Nat.mul_mod, hT, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod, h12, ← Nat.add_mod]
    rw [Nat.mul_succ, ← terrasIter_add, hone, Nat.add_mod, hprev, ← Nat.add_mod, Nat.add_assoc]

/-! ### 3. The shifting block -/

/-- **Shifting block** `monksBlock g ++ 0^p ++ 1^(g+1) ++ 0^k` (`true` = odd step). With the
right `g`, `p`, `k` it adds `12⁻¹` modulo `b` and ends in a chosen unit class mod `3^F`. -/
def shiftBlock (g p k : Nat) : List Bool :=
  monksBlock g ++ List.replicate p false ++ (List.replicate (g + 1) true ++ List.replicate k false)

/-- The shifting block has length `(3g + 3) + p + (g + 1 + k)`. -/
theorem shiftBlock_length (g p k : Nat) :
    (shiftBlock g p k).length = (3 * g + 3) + p + (g + 1 + k) := by
  simp [shiftBlock, monksBlock_length]
  omega

/-- The shifting block has `2 * (g + 1)` odd steps. -/
theorem countOnes_shiftBlock (g p k : Nat) : countOnes (shiftBlock g p k) = (g + 1) + (g + 1) := by
  simp only [shiftBlock, countOnes_append, countOnes_monksBlock, countOnes_replicate_false,
    countOnes_replicate_true]

/-- A run of odd steps then halvings, `1^c 0^k`, has offset `3^c - 2^c` (the run's offset). -/
theorem bernsteinOffset_ones_zeros (c k : Nat) :
    bernsteinOffset (List.replicate c true ++ List.replicate k false) =
      bernsteinOffset (List.replicate c true) := by
  rw [bernsteinOffset_append, bernsteinOffset_replicate_false, countOnes_replicate_false]
  simp

/-- Closed form of the offset of the shifting block. -/
theorem bernsteinOffset_shiftBlock (g p k : Nat) :
    bernsteinOffset (shiftBlock g p k) = 3 ^ (g + 1) * bernsteinOffset (monksBlock g) +
      2 ^ (monksBlock g).length * (2 ^ p * bernsteinOffset (List.replicate (g + 1) true)) := by
  rw [shiftBlock, List.append_assoc, bernsteinOffset_append, bernsteinOffset_append,
    bernsteinOffset_ones_zeros, bernsteinOffset_replicate_false]
  simp [countOnes_append, countOnes_replicate_false, countOnes_replicate_true]

/-- **The shifting block adds `12⁻¹`:** if `2^(g+1) ≡ 3^(g+1) ≡ 1 (mod b)`, then
`12 * bernsteinOffset (shiftBlock g p k) ≡ 1 (mod b)`. -/
theorem twelve_mul_bernsteinOffset_shiftBlock {g b : Nat} (p k : Nat)
    (h2 : 2 ^ (g + 1) % b = 1 % b) (h3 : 3 ^ (g + 1) % b = 1 % b) :
    12 * bernsteinOffset (shiftBlock g p k) % b = 1 % b := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
  have hD : bernsteinOffset (List.replicate (g + 1) true) % b = 0 % b := by
    apply add_const_mod_eq (c := 2 ^ (g + 1)) hb
    rw [bernsteinOffset_replicate_true, h3, Nat.zero_add, h2]
  have hM : 2 ^ (monksBlock g).length % b = 1 % b := by
    rw [monksBlock_length, show 3 * g + 3 = (g + 1) * 3 by omega]
    exact pow_mul_mod_eq_one h2 3
  have hX : bernsteinOffset (shiftBlock g p k) % b = bernsteinOffset (monksBlock g) % b := by
    rw [bernsteinOffset_shiftBlock, Nat.add_mod, mul_mod_of_mod_eq_one h3,
      mul_mod_of_mod_eq_one hM, Nat.mul_mod (2 ^ p), hD]
    simp
  rw [Nat.mul_mod, hX, ← Nat.mul_mod, twelve_mul_bernsteinOffset_monksBlock h2 h3]

/-- **End point of a run `1^c 0^k`:** if `u` follows it, then
`2^(c+k) * T^(c+k)(u) + 2^c = 3^c * (u + 1)`. -/
theorem terrasIter_ones_zeros {c k u : Nat}
    (hv : terrasParityVec (c + k) u = List.replicate c true ++ List.replicate k false) :
    2 ^ (c + k) * terrasIter (c + k) u + 2 ^ c = 3 ^ c * (u + 1) := by
  have haff := terrasIter_affine (c + k) u
  rw [hv, bernsteinOffset_ones_zeros, countOnes_append, countOnes_replicate_true,
    countOnes_replicate_false, Nat.add_zero] at haff
  have hD := bernsteinOffset_replicate_true c
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **A run `1^c 0^k` fixes the class mod `3^F`:** if `F ≤ c`, `a * 2^k ≡ -1 (mod 3^F)` and `u`
follows `1^c 0^k`, then `T^(c+k)(u) ≡ a (mod 3^F)`, whatever `u` is. -/
theorem terrasIter_ones_zeros_mod {c k u a F : Nat} (hF : F ≤ c)
    (ha : a * 2 ^ k % 3 ^ F = (3 ^ F - 1) % 3 ^ F)
    (hv : terrasParityVec (c + k) u = List.replicate c true ++ List.replicate k false) :
    terrasIter (c + k) u % 3 ^ F = a % 3 ^ F := by
  have hpos : 0 < 3 ^ F := Nat.pow_pos (by decide)
  have hend := terrasIter_ones_zeros hv
  have hcop : Nat.Coprime (2 ^ k) (3 ^ F) := Nat.Coprime.pow k F (by decide)
  have hdvd : 3 ^ F ∣ 2 ^ c * (2 ^ k * terrasIter (c + k) u + 1) := by
    have h1 : 2 ^ c * (2 ^ k * terrasIter (c + k) u + 1) = 3 ^ c * (u + 1) := by
      rw [← hend, Nat.pow_add]; grind
    rw [h1]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 hF) (Nat.dvd_mul_right _ _)
  have hT : 3 ^ F ∣ 2 ^ k * terrasIter (c + k) u + 1 :=
    (Nat.Coprime.pow c F (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hdvd
  have hA : (2 ^ k * a + 1) % 3 ^ F = 0 := by
    rw [Nat.add_mod, Nat.mul_comm, ha, ← Nat.add_mod, Nat.sub_add_cancel hpos, Nat.mod_self]
  apply mod_eq_of_mul_mod_eq hcop
  apply add_const_mod_eq (c := 1) hpos
  rw [Nat.mod_eq_zero_of_dvd hT, hA]

/-- **The shifting block fixes the class mod `3^F`:** if `F ≤ g + 1`,
`a * 2^k ≡ -1 (mod 3^F)` and `v` follows `shiftBlock g p k`, then the end point of the block is
`≡ a (mod 3^F)`. -/
theorem terrasIter_shiftBlock_mod_three_pow {g p k a F v : Nat} (hF : F ≤ g + 1)
    (ha : a * 2 ^ k % 3 ^ F = (3 ^ F - 1) % 3 ^ F)
    (hv : terrasParityVec (shiftBlock g p k).length v = shiftBlock g p k) :
    terrasIter (shiftBlock g p k).length v % 3 ^ F = a % 3 ^ F := by
  have hlen : (shiftBlock g p k).length = (monksBlock g ++ List.replicate p false).length +
      (g + 1 + k) := by
    rw [shiftBlock_length, List.length_append, monksBlock_length, List.length_replicate]
  rw [hlen, terrasParityVec_add, shiftBlock] at hv
  obtain ⟨-, htail⟩ := List.append_inj hv (by simp [terrasParityVec_length])
  rw [hlen, ← terrasIter_add]
  exact terrasIter_ones_zeros_mod hF ha htail

/-! ### 4. Forward step: from `b` copies of a block to the progression -/

/-- For `b > 0`, some `1 ≤ i ≤ b` has `z + i ≡ a (mod b)`. -/
theorem exists_index_add_mod_eq {b : Nat} (hb : 0 < b) (z a : Nat) :
    ∃ i, 1 ≤ i ∧ i ≤ b ∧ (z + i) % b = a % b := by
  have hX := Nat.div_add_mod (z + a * (b - 1)) b
  have hlt := Nat.mod_lt (z + a * (b - 1)) hb
  refine ⟨b - (z + a * (b - 1)) % b, by omega, by omega, ?_⟩
  apply add_const_mod_eq (c := a * (b - 1)) hb
  have h1 : z + (b - (z + a * (b - 1)) % b) + a * (b - 1) =
      b * ((z + a * (b - 1)) / b + 1) := by
    rw [Nat.mul_succ]; omega
  have h2 : a + a * (b - 1) = b * a := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_comm (c + 1), Nat.mul_succ]; omega
  rw [h1, h2, Nat.mul_mod_right, Nat.mul_mod_right]

/-- **Forward step:** let `B` be a block with `2^|B| ≡ 3^(countOnes B) ≡ 1` and
`12 * bernsteinOffset B ≡ 1 (mod b)` whose end point is always `≡ a (mod 3^F)`. If every
`a + 3^F * b * n` reaches `1`, so does every `z ≥ a * 2^(|B| b)` whose orbit follows `b` copies
of `B`: some `1 ≤ i ≤ b` copies take `z` into the progression. -/
theorem reachesOne_of_follows_blocks {B : List Bool} {a F b z : Nat} (h6 : Nat.Coprime 6 b)
    (h2 : 2 ^ B.length % b = 1 % b) (h3 : 3 ^ countOnes B % b = 1 % b)
    (h12 : 12 * bernsteinOffset B % b = 1 % b)
    (hend : ∀ v, terrasParityVec B.length v = B → terrasIter B.length v % 3 ^ F = a % 3 ^ F)
    (h : ∀ n, ∃ k, collatzIter k (a + 3 ^ F * b * n) = 1)
    (hz : terrasParityVec (B.length * b) z = (List.replicate b B).flatten)
    (hza : a * 2 ^ (B.length * b) ≤ z) :
    ∃ k, collatzIter k z = 1 := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h6)
  have hv := terrasParityVec_of_replicate b hz
  obtain ⟨i, hi1, hib, hmod⟩ := exists_index_add_mod_eq hb (12 * z) (12 * a)
  have hshift := twelve_mul_terrasIter_block_pow h2 h3 h12 i (fun j hj => hv j (by omega))
  have hmb : terrasIter (B.length * i) z % b = a % b :=
    mod_eq_of_mul_mod_eq (coprime_twelve_of_coprime_six h6) (by rw [hshift, hmod])
  have hm3 : terrasIter (B.length * i) z % 3 ^ F = a % 3 ^ F := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.mul_succ, ← terrasIter_add]
    exact hend _ (hv j (by omega))
  have hle : a ≤ terrasIter (B.length * i) z := by
    apply le_terrasIter_of_mul_two_pow_le
    refine Nat.le_trans (Nat.mul_le_mul_left a ?_) hza
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hib)
  have hcop : Nat.Coprime (3 ^ F) b :=
    Nat.Coprime.pow_left F (Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) h6)
  obtain ⟨t, ht⟩ := eq_add_mul_of_mod_eq_of_mod_eq hcop hle hm3 hmb
  obtain ⟨k, hk⟩ := h t
  refine ⟨B.length * i + countOnes (terrasParityVec (B.length * i) z) + k, ?_⟩
  rw [← collatzIter_add, collatzIter_eq_terrasIter, ht, hk]

/-- **From blocks to the conjecture:** with `B` as in `reachesOne_of_follows_blocks`, if every
`a + 3^F * b * n` reaches `1`, the conjecture holds. The numbers following `b` copies of `B` form
a class modulo `2^(|B| b)`, and its large members form a progression with difference
`2^(|B| b)`, to which `collatzConjecture_of_progression` applies. -/
theorem collatzConjecture_of_blocks {B : List Bool} {a F b : Nat} (h6 : Nat.Coprime 6 b)
    (h2 : 2 ^ B.length % b = 1 % b) (h3 : 3 ^ countOnes B % b = 1 % b)
    (h12 : 12 * bernsteinOffset B % b = 1 % b)
    (hend : ∀ v, terrasParityVec B.length v = B → terrasIter B.length v % 3 ^ F = a % 3 ^ F)
    (h : ∀ n, ∃ k, collatzIter k (a + 3 ^ F * b * n) = 1) : CollatzConjecture := by
  have hw := (terrasVecWitness_spec (List.replicate b B).flatten).2
  rw [length_flatten_replicate] at hw
  apply collatzConjecture_of_progression
    (terrasVecWitness (List.replicate b B).flatten +
      2 ^ (B.length * b) * (a * 2 ^ (B.length * b))) (B.length * b) 0
  intro n _
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_assoc, ← Nat.mul_add]
  apply reachesOne_of_follows_blocks h6 h2 h3 h12 hend h
  · rw [(terrasParityVec_mod_two_pow _ _ _).1, hw]
  · have h1 := Nat.le_mul_of_pos_left (a * 2 ^ (B.length * b))
      (Nat.pow_pos (by decide : 0 < 2) (n := B.length * b))
    have h2 := Nat.mul_le_mul_left (2 ^ (B.length * b))
      (Nat.le_add_right (a * 2 ^ (B.length * b)) n)
    omega

/-- If `x ≡ 1` and `y ≡ 1 (mod b)`, then `x * y ≡ 1 (mod b)`. -/
theorem mul_mod_eq_one {x y b : Nat} (hx : x % b = 1 % b) (hy : y % b = 1 % b) :
    x * y % b = 1 % b := by
  rw [mul_mod_of_mod_eq_one hx, hy]

/-- **Monks, difference `3^F * b`, unit class:** if `F ≥ 1`, `b` is coprime to `6`,
`a % 3 ≠ 0` and every `a + 3^F * b * n` reaches `1`, the conjecture holds. -/
theorem collatzConjecture_of_progression_three_pow_mul {a F b : Nat} (hF : 1 ≤ F) (hb : 0 < b)
    (h6 : Nat.Coprime 6 b) (ha : a % 3 ≠ 0)
    (h : ∀ n, ∃ k, collatzIter k (a + 3 ^ F * b * n) = 1) : CollatzConjecture := by
  obtain ⟨g, hgF, hg2, hg3⟩ := exists_two_three_pow_mod_eq_one hb h6 F
  obtain ⟨o, ho, ho2⟩ :=
    exists_pow_mod_eq_one hb (Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) h6)
  have hu : (3 ^ F - 1) % 3 ≠ 0 := by
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have : 0 < 3 ^ F' := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega
  obtain ⟨k, -, hk⟩ := mul_two_pow_hits F a (3 ^ F - 1) 0 ha hu
  have hlen : (3 * g + 3) + (o - 1) * (g + 1 + k) + (g + 1 + k) =
      (g + 1) * 3 + o * (g + 1 + k) := by
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul o' 1, Nat.one_mul]; omega
  apply collatzConjecture_of_blocks (B := shiftBlock g ((o - 1) * (g + 1 + k)) k) h6 _ _
    (twelve_mul_bernsteinOffset_shiftBlock _ k hg2 hg3)
    (fun v hv => terrasIter_shiftBlock_mod_three_pow (by omega) hk hv) h
  · rw [shiftBlock_length, hlen, Nat.pow_add]
    exact mul_mod_eq_one (pow_mul_mod_eq_one hg2 3) (pow_mul_mod_eq_one ho2 _)
  · rw [countOnes_shiftBlock, Nat.pow_add]
    exact mul_mod_eq_one hg3 hg3

/-! ### 5. Removing `2^e` and the general difference -/

/-- For odd `m > 0`, the progression `x + 2^L * q` meets every class modulo `m`. -/
theorem exists_add_two_pow_mul_mod_eq {m : Nat} (hm : 0 < m) (h2 : Nat.Coprime 2 m)
    (x a L : Nat) : ∃ q, (x + 2 ^ L * q) % m = a % m := by
  obtain ⟨q, hq⟩ := exists_mul_two_pow_mod_eq hm h2 L (a + (m - 1) * x)
  refine ⟨q, ?_⟩
  have hm1 : m * x = x + (m - 1) * x := by
    obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hsum : x + (a + (m - 1) * x) = a + m * x := by omega
  rw [Nat.add_mod, hq, ← Nat.add_mod, hsum, Nat.add_mul_mod_self_left]

/-- The start `x + 2^(e+1) * (q + 3^f * b * s)` lies on the progression
`a + 2^e * 3^f * b * t` when `x ≡ a (mod 2^e)`, `x + 2^(e+1) q ≡ a (mod 3^f b)` and `s ≥ a`. -/
theorem start_eq_progression {a e f b x q s : Nat} (hb : 0 < b) (h6 : Nat.Coprime 6 b)
    (hx : x % 2 ^ e = a % 2 ^ e) (hq : (x + 2 ^ (e + 1) * q) % (3 ^ f * b) = a % (3 ^ f * b))
    (hs : a ≤ s) : ∃ t, x + 2 ^ (e + 1) * (q + 3 ^ f * b * s) = a + 2 ^ e * 3 ^ f * b * t := by
  have hodd : Nat.Coprime 2 (3 ^ f * b) := Nat.Coprime.mul_right
    (Nat.Coprime.pow_right f (by decide)) (Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) h6)
  have hle : a ≤ x + 2 ^ (e + 1) * (q + 3 ^ f * b * s) := by
    have h1 : s ≤ 3 ^ f * b * s :=
      Nat.le_mul_of_pos_left s (Nat.mul_pos (Nat.pow_pos (by decide)) hb)
    have h2 := Nat.le_mul_of_pos_left (q + 3 ^ f * b * s) (Nat.pow_pos (by decide : 0 < 2)
      (n := e + 1))
    omega
  have hm2 : (x + 2 ^ (e + 1) * (q + 3 ^ f * b * s)) % 2 ^ e = a % 2 ^ e := by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.add_mul_mod_self_left, hx]
  have hm3 : (x + 2 ^ (e + 1) * (q + 3 ^ f * b * s)) % (3 ^ f * b) = a % (3 ^ f * b) := by
    rw [show x + 2 ^ (e + 1) * (q + 3 ^ f * b * s) =
      (x + 2 ^ (e + 1) * q) + 3 ^ f * b * (2 ^ (e + 1) * s) by grind,
      Nat.add_mul_mod_self_left, hq]
  obtain ⟨t, ht⟩ := eq_add_mul_of_mod_eq_of_mod_eq (Nat.Coprime.pow_left e hodd) hle hm2 hm3
  exact ⟨t, by rw [ht]; simp only [Nat.mul_assoc]⟩

/-- **Monks (2006), difference `2^e * 3^f * b`:** if `b > 0` is coprime to `6` and every
positive member of `a + 2^e * 3^f * b * n` reaches `1`, the conjecture holds. A subclass of the
progression is carried by `K` Collatz steps onto a whole progression `a1 + 3^(c+f) * b * n`
with `a1 % 3 ≠ 0` (`progression_outputs`), which then reaches `1`. -/
theorem collatzConjecture_of_progression_general (a e f b : Nat) (hb : 0 < b)
    (h6 : Nat.Coprime 6 b)
    (h : ∀ n, 0 < a + 2 ^ e * 3 ^ f * b * n →
      ∃ k, collatzIter k (a + 2 ^ e * 3 ^ f * b * n) = 1) : CollatzConjecture := by
  obtain ⟨x, M0, c, K, hx, hM0, hc, hout⟩ := progression_outputs e a
  have hodd : Nat.Coprime 2 (3 ^ f * b) := Nat.Coprime.mul_right
    (Nat.Coprime.pow_right f (by decide)) (Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) h6)
  obtain ⟨q, hq⟩ :=
    exists_add_two_pow_mul_mod_eq (Nat.mul_pos (Nat.pow_pos (by decide)) hb) hodd x a (e + 1)
  obtain ⟨c1, rfl⟩ : ∃ c1, c = c1 + 1 := ⟨c - 1, by omega⟩
  apply collatzConjecture_of_progression_three_pow_mul (a := M0 + 3 ^ (c1 + 1) * q +
    3 ^ (c1 + 1 + f) * b * a) (F := c1 + 1 + f) (by omega) hb h6
  · rw [show c1 + 1 + f = (c1 + f) + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    have : M0 + 3 ^ c1 * 3 * q + 3 ^ (c1 + f) * 3 * b * a =
        M0 + 3 * (3 ^ c1 * q + 3 ^ (c1 + f) * b * a) := by grind
    omega
  · intro n
    obtain ⟨t, ht⟩ := start_eq_progression (s := a + n) hb h6 hx hq (Nat.le_add_right a n)
    have hK : collatzIter K (a + 2 ^ e * 3 ^ f * b * t) =
        M0 + 3 ^ (c1 + 1) * q + 3 ^ (c1 + 1 + f) * b * a + 3 ^ (c1 + 1 + f) * b * n := by
      rw [← ht, hout, Nat.pow_add 3 (c1 + 1) f]; grind
    have hpos : 0 < a + 2 ^ e * 3 ^ f * b * t := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0, collatzIter_zero_start] at hK
      omega
    obtain ⟨k, hk⟩ := h t hpos
    exact ⟨_, reachesOne_of_ancestor hK hk⟩

/-- **Monks (2006), STRUCT-003:** for every `a` and every difference `d > 0`, the conjecture holds
iff every positive member of the progression `a + d * n` reaches `1`. -/
theorem collatzConjecture_iff_progression_of_pos (a d : Nat) (hd : 0 < d) :
    CollatzConjecture ↔ ∀ n, 0 < a + d * n → ∃ k, collatzIter k (a + d * n) = 1 := by
  refine ⟨fun hc _ hn => hc _ hn, fun h => ?_⟩
  obtain ⟨e, f, b, rfl, hb, h6⟩ := exists_two_three_mul_coprime_six d hd
  exact collatzConjecture_of_progression_general a e f b hb h6 h

end SolveCollatz

end
