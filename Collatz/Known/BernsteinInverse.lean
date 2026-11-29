/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.TerrasParity

/-!
# Bernstein's inverse of the Terras parity map, at level `k` (`STRUCT-004`)

Lagarias (The 3x+1 problem and its generalizations, Amer. Math. Monthly 92 (1985)) showed that
sending `x ∈ ℤ_2` to its parity sequence conjugates the 2-adic Terras map to the shift.
Bernstein (A noniterative 2-adic statement of the 3N+1 conjecture, Proc. AMS 121 (1994)) wrote
the inverse explicitly. If the ones of the
parity sequence sit at positions `d_0 < d_1 < ⋯`, then
`x = -∑ᵢ 3^(-(i+1)) * 2^(d_i)` in `ℤ_2`.

This file proves the finite form, which needs no `ℤ_2`. For a parity vector `v` of length `k`
with `m` ones at positions `d_0 < ⋯ < d_(m-1)`, put
`bernsteinOffset v = ∑ᵢ 3^(m-1-i) * 2^(d_i)`. Then:

- `terrasIter_affine`: `2^k * T^k(n) = 3^m * n + bernsteinOffset v` for `v` the parity vector
  of `n` (the Terras affine formula).
- `bernsteinResidue v = ((2^k - 1) * bernsteinOffset v * u^m) % 2^k`, where `u` is the inverse
  of `3` mod `2^k`. This is Bernstein's sum `-∑ᵢ 3^(-(i+1)) * 2^(d_i)` reduced mod `2^k`:
  multiplying by `2^k - 1` negates and `u^m` divides by `3^m`.
- `terrasParityVec_bernsteinResidue`: the residue has parity vector `v`.
- `mod_two_pow_eq_bernsteinResidue`: every `n` is congruent mod `2^k` to the Bernstein residue
  of its own parity vector.

So `bernsteinResidue` and `terrasParityVec k` are inverse bijections between length-`k`
vectors and residues mod `2^k`, and the inverse is the closed formula above rather than the
digit-by-digit search of `terrasVecWitness`.
-/

@[expose] public section

namespace SolveCollatz

/-! ### 1. The affine formula -/

/-- Affine offset of a parity vector: `∑ᵢ 3^(m-1-i) * 2^(d_i)`, where `m` is the number of ones
and `d_0 < ⋯ < d_(m-1)` are their positions. Computed head first:
the offset of `b :: bs` is `3^(countOnes bs)` (if `b`) plus twice the offset of `bs`. -/
def bernsteinOffset : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 3 ^ countOnes bs else 0) + 2 * bernsteinOffset bs

/-- **Terras affine formula:** after `k` Terras steps,
`2^k * T^k(n) = 3^m * n + bernsteinOffset v`, where `v` is the length-`k` parity vector of `n`
and `m = countOnes v`. -/
theorem terrasIter_affine (k n : Nat) :
    2 ^ k * terrasIter k n =
      3 ^ countOnes (terrasParityVec k n) * n + bernsteinOffset (terrasParityVec k n) := by
  induction k generalizing n with
  | zero => simp [terrasIter, terrasParityVec, countOnes, bernsteinOffset]
  | succ k ih =>
    have hih := ih (terrasStep n)
    generalize terrasParityVec k (terrasStep n) = v at hih
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hb : (n % 2 == 1) = false := by simp [heven]
      obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h := ⟨n / 2, by omega⟩
      have hst : terrasStep (2 * h) = h := by rw [terrasStep_even heven]; omega
      simp only [terrasIter, terrasParityVec, hb, countOnes, bernsteinOffset,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [hst] at hih ⊢
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, hih]
      grind
    · have hb : (n % 2 == 1) = true := by simp [hodd]
      obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h + 1 := ⟨n / 2, by omega⟩
      have hst : terrasStep (2 * h + 1) = 3 * h + 2 := by rw [terrasStep_odd hodd]; omega
      simp only [terrasIter, terrasParityVec, hb, countOnes, bernsteinOffset, ↓reduceIte]
      rw [hst] at hih ⊢
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, hih, Nat.add_comm 1, Nat.pow_succ]
      grind

/-- The parity vector of `n` makes `3^m * n + bernsteinOffset v` divisible by `2^k`. -/
theorem bernstein_dvd (k n : Nat) :
    (3 ^ countOnes (terrasParityVec k n) * n + bernsteinOffset (terrasParityVec k n))
      % 2 ^ k = 0 := by
  rw [← terrasIter_affine, Nat.mul_mod_right]

/-! ### 2. Cancelling powers of `3` mod `2^k` -/

/-- The inverse of `3` modulo `2^k`, from the Hensel lift `inv3ModTwoPow`. -/
def inv3 (k : Nat) : Nat := inv3ModTwoPow k 1

/-- `3^m * (inv3 k)^m` is `1` modulo `2^k`. -/
theorem three_pow_mul_inv3_pow_mod (k m : Nat) :
    (3 ^ m * inv3 k ^ m) % 2 ^ k = 1 % 2 ^ k := by
  have h3 : (3 * inv3 k) % 2 ^ k = 1 % 2 ^ k := (inv3ModTwoPow_spec k 1).2
  rw [← Nat.mul_pow, Nat.pow_mod, h3, ← Nat.pow_mod, Nat.one_pow]

/-- Multiplication by `3^m` is injective on residues mod `2^k`. -/
theorem three_pow_mul_mod_inj {k m a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : (3 ^ m * a) % 2 ^ k = (3 ^ m * b) % 2 ^ k) : a = b := by
  have hu := three_pow_mul_inv3_pow_mod k m
  have key : ∀ x, (inv3 k ^ m * (3 ^ m * x)) % 2 ^ k = x % 2 ^ k := by
    intro x
    rw [← Nat.mul_assoc, Nat.mul_comm (inv3 k ^ m), Nat.mul_mod, hu, ← Nat.mul_mod,
      Nat.one_mul]
  have hab : a % 2 ^ k = b % 2 ^ k := by
    rw [← key a, ← key b, Nat.mul_mod, h, ← Nat.mul_mod]
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab

/-- Adding the same `c` on both sides can be cancelled modulo `M > 0`. -/
theorem add_right_mod_cancel {x y c M : Nat} (hM : 0 < M)
    (h : (x + c) % M = (y + c) % M) : x % M = y % M := by
  have hr := Nat.mod_lt c hM
  have hc := Nat.mod_add_div c M
  have ex : x + c + (M - c % M) = x + M * (c / M + 1) := by rw [Nat.mul_succ]; omega
  have ey : y + c + (M - c % M) = y + M * (c / M + 1) := by rw [Nat.mul_succ]; omega
  rw [← Nat.add_mul_mod_self_left x M (c / M + 1), ← Nat.add_mul_mod_self_left y M (c / M + 1),
    ← ex, ← ey, Nat.add_mod (x + c), h, ← Nat.add_mod]

/-- At most one residue `r < 2^k` makes `3^m * r + c` divisible by `2^k`. -/
theorem bernstein_unique {k m c a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (hA : (3 ^ m * a + c) % 2 ^ k = 0) (hB : (3 ^ m * b + c) % 2 ^ k = 0) : a = b := by
  apply three_pow_mul_mod_inj (m := m) ha hb
  exact add_right_mod_cancel (Nat.two_pow_pos k) (by rw [hA, hB])

/-! ### 3. Bernstein's residue -/

/-- **Bernstein's inverse at level `k`:** the residue mod `2^k` with parity vector `v`, namely
`-bernsteinOffset v / 3^m` mod `2^k`, written as
`((2^k - 1) * bernsteinOffset v * (inv3 k)^m) % 2^k` with `k = v.length` and
`m = countOnes v`. This is Bernstein's `-∑ᵢ 3^(-(i+1)) * 2^(d_i)` reduced mod `2^k`. -/
def bernsteinResidue (v : List Bool) : Nat :=
  ((2 ^ v.length - 1) * bernsteinOffset v * inv3 v.length ^ countOnes v) % 2 ^ v.length

/-- `bernsteinResidue v` is a residue below `2^k`. -/
theorem bernsteinResidue_lt (v : List Bool) : bernsteinResidue v < 2 ^ v.length :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The defining congruence: `3^m * bernsteinResidue v + bernsteinOffset v ≡ 0 (mod 2^k)`. -/
theorem bernsteinResidue_dvd (v : List Bool) :
    (3 ^ countOnes v * bernsteinResidue v + bernsteinOffset v) % 2 ^ v.length = 0 := by
  unfold bernsteinResidue
  generalize hM : 2 ^ v.length = M
  generalize bernsteinOffset v = c
  generalize countOnes v = m
  have hu : (3 ^ m * inv3 v.length ^ m) % M = 1 % M := by
    rw [← hM]; exact three_pow_mul_inv3_pow_mod v.length m
  have hM1 : 1 ≤ M := by rw [← hM]; exact Nat.two_pow_pos _
  have hlhs : 3 ^ m * ((M - 1) * c * inv3 v.length ^ m) =
      (3 ^ m * inv3 v.length ^ m) * ((M - 1) * c) := by grind
  have hsum : (M - 1) * c + c = M * c := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hM1]
  have hred : (3 ^ m * (((M - 1) * c * inv3 v.length ^ m) % M)) % M = ((M - 1) * c) % M := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hlhs, Nat.mul_mod, hu, ← Nat.mul_mod,
      Nat.one_mul]
  rw [Nat.add_mod, hred, ← Nat.add_mod, hsum, Nat.mul_mod_right]

/-- **Bernstein's formula inverts the parity map:** for every parity vector `v` of length `k`,
the residue `bernsteinResidue v` has parity vector `v`. -/
theorem terrasParityVec_bernsteinResidue (v : List Bool) :
    terrasParityVec v.length (bernsteinResidue v) = v := by
  have hw := terrasVecWitness_spec v
  have hdw := bernstein_dvd v.length (terrasVecWitness v)
  rw [hw.2] at hdw
  rw [bernstein_unique (bernsteinResidue_lt v) hw.1 (bernsteinResidue_dvd v) hdw, hw.2]

/-- **The parity map inverts Bernstein's formula:** every `n` is congruent mod `2^k` to the
Bernstein residue of its own length-`k` parity vector. -/
theorem mod_two_pow_eq_bernsteinResidue (k n : Nat) :
    n % 2 ^ k = bernsteinResidue (terrasParityVec k n) := by
  have hlen := terrasParityVec_length k n
  have hd := bernsteinResidue_dvd (terrasParityVec k n)
  rw [hlen] at hd
  have hdn := bernstein_dvd k n
  have hmod : (3 ^ countOnes (terrasParityVec k n) * (n % 2 ^ k) +
      bernsteinOffset (terrasParityVec k n)) % 2 ^ k = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hdn]
  have hlt := bernsteinResidue_lt (terrasParityVec k n)
  rw [hlen] at hlt
  exact bernstein_unique (Nat.mod_lt n (Nat.two_pow_pos k)) hlt hmod hd

/-- Bernstein residues of distinct length-`k` parity vectors are distinct. -/
theorem bernsteinResidue_inj {v w : List Bool} (hlen : v.length = w.length)
    (h : bernsteinResidue v = bernsteinResidue w) : v = w := by
  rw [← terrasParityVec_bernsteinResidue v, ← terrasParityVec_bernsteinResidue w, h, hlen]

/-- Sanity check at level `4`: the vector `[1, 1, 0, 1]` has residue `11`
(`11 → 17 → 26 → 13 → 20`). -/
theorem bernsteinResidue_example : bernsteinResidue [true, true, false, true] = 11 := by
  decide

end SolveCollatz
