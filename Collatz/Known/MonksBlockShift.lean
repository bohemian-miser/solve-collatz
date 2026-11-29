/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.BernsteinInverse
public import Collatz.Known.MonksOrder

/-!
# Monks' shifting block modulo `b` (`STRUCT-003B`, block step)

K. M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture*,
Proc. Amer. Math. Soc. 134 (2006), 2861-2872, moves an orbit through every residue class
modulo `b` (coprime to `6`) with a fixed parity block that adds a constant modulo `b`.
This file proves that step for the Terras map `terrasStep`.

* `terrasIter_mod_of_parityVec`: if `n` follows a block `v` of length `ℓ` with
  `2^ℓ ≡ 1` and `3^(countOnes v) ≡ 1 (mod b)`, then `T^ℓ(n) ≡ n + bernsteinOffset v (mod b)`.
* `monksBlock f` is `0^f 1 0^f 1^f 0 0` (`true` = odd step). Its length is `3f + 3` and it has
  `f + 1` odd steps.
* `twelve_mul_bernsteinOffset_monksBlock`: when `2^(f+1) ≡ 3^(f+1) ≡ 1 (mod b)`,
  the offset `C` of the block satisfies `12 * C ≡ 1 (mod b)`.
* `twelve_mul_terrasIter_monksBlock`: so an `n` following the block has
  `12 * T^(3f+3)(n) ≡ 12 * n + 1 (mod b)`.
* `twelve_mul_terrasIter_monksBlock_pow`: following `j` copies of the block gives
  `12 * T^(j(3f+3))(n) ≡ 12 * n + j (mod b)`; since `12` is a unit mod `b`, `j` copies reach
  every residue class.

With the Terras convention the block adds `12⁻¹`, not `1`, modulo `b`; for example
`b = 5, f = 3` gives offset `2648 ≡ 3 ≡ 12⁻¹ (mod 5)`. That `12⁻¹` is a unit is all the
assembly needs. Realising the block inside a residue class is `STRUCT-003A`.
-/

@[expose] public section

namespace SolveCollatz

/-! ### 1. A block whose powers of `2` and `3` are `1` modulo `b` adds its offset -/

/-- If `P ≡ 1 (mod b)`, multiplying by `P` does not change a residue modulo `b`. -/
theorem mul_mod_of_mod_eq_one {P b : Nat} (hP : P % b = 1 % b) (t : Nat) :
    (P * t) % b = t % b := by
  rw [Nat.mul_mod, hP, ← Nat.mul_mod, Nat.one_mul]

/-- **A block shifts by its offset:** if the length-`ℓ` parity vector of `n` is `v`,
`2^ℓ ≡ 1` and `3^(countOnes v) ≡ 1 (mod b)`, then
`T^ℓ(n) ≡ n + bernsteinOffset v (mod b)`. -/
theorem terrasIter_mod_of_parityVec {ℓ n b : Nat} {v : List Bool}
    (hv : terrasParityVec ℓ n = v) (h2 : 2 ^ ℓ % b = 1 % b)
    (h3 : 3 ^ countOnes v % b = 1 % b) :
    terrasIter ℓ n % b = (n + bernsteinOffset v) % b := by
  have haff := terrasIter_affine ℓ n
  rw [hv] at haff
  rw [← mul_mod_of_mod_eq_one h2, haff, Nat.add_mod, mul_mod_of_mod_eq_one h3, ← Nat.add_mod]

/-! ### 2. Offsets of concatenations and constant blocks -/

/-- **Offset of a concatenation:** running `u` and then `w` gives
`bernsteinOffset (u ++ w) = 3^(countOnes w) * bernsteinOffset u + 2^|u| * bernsteinOffset w`. -/
theorem bernsteinOffset_append (u w : List Bool) :
    bernsteinOffset (u ++ w) =
      3 ^ countOnes w * bernsteinOffset u + 2 ^ u.length * bernsteinOffset w := by
  induction u with
  | nil => simp [bernsteinOffset]
  | cons b bs ih =>
    simp only [List.cons_append, bernsteinOffset, ih, countOnes_append, List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_add, Nat.pow_succ] <;> grind

/-- A block of even steps has offset `0`. -/
theorem bernsteinOffset_replicate_false (f : Nat) :
    bernsteinOffset (List.replicate f false) = 0 := by
  induction f with
  | zero => rfl
  | succ f ih => simp [List.replicate_succ, bernsteinOffset, ih]

/-- A block of `f` even steps has no odd steps. -/
theorem countOnes_replicate_false (f : Nat) : countOnes (List.replicate f false) = 0 := by
  induction f with
  | zero => rfl
  | succ f ih => simp [List.replicate_succ, countOnes, ih]

/-- A block of `f` odd steps has `f` odd steps. -/
theorem countOnes_replicate_true (f : Nat) : countOnes (List.replicate f true) = f := by
  induction f with
  | zero => rfl
  | succ f ih => simp [List.replicate_succ, countOnes, ih]; omega

/-- A block of `f` odd steps has offset `3^f - 2^f`, stated without subtraction. -/
theorem bernsteinOffset_replicate_true (f : Nat) :
    bernsteinOffset (List.replicate f true) + 2 ^ f = 3 ^ f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    simp only [List.replicate_succ, bernsteinOffset, ↓reduceIte, countOnes_replicate_true,
      Nat.pow_succ]
    omega

/-! ### 3. Monks' block -/

/-- **Monks' block** `0^f 1 0^f 1^f 0 0` as a Terras parity vector (`true` = odd step). -/
def monksBlock (f : Nat) : List Bool :=
  List.replicate f false ++ true :: List.replicate f false ++ List.replicate f true ++
    [false, false]

/-- Monks' block has length `3f + 3`. -/
theorem monksBlock_length (f : Nat) : (monksBlock f).length = 3 * f + 3 := by
  simp [monksBlock]; omega

/-- Monks' block has `f + 1` odd steps. -/
theorem countOnes_monksBlock (f : Nat) : countOnes (monksBlock f) = f + 1 := by
  simp only [monksBlock, List.append_assoc, List.cons_append, countOnes_append, countOnes,
    countOnes_replicate_false, countOnes_replicate_true, ↓reduceIte, Bool.false_eq_true]
  omega

/-- Closed form of the offset of Monks' block, with `D = bernsteinOffset (1^f) = 3^f - 2^f`:
`C = 2^f * (3^f + 2 * (2^f * D))`. -/
theorem bernsteinOffset_monksBlock (f : Nat) :
    bernsteinOffset (monksBlock f) =
      2 ^ f * (3 ^ f + 2 * (2 ^ f * bernsteinOffset (List.replicate f true))) := by
  simp only [monksBlock, List.append_assoc, List.cons_append, bernsteinOffset_append,
    bernsteinOffset_replicate_false, List.length_replicate, bernsteinOffset, countOnes,
    countOnes_append, countOnes_replicate_false, countOnes_replicate_true, ↓reduceIte,
    Bool.false_eq_true]
  simp

/-- Integer identity behind the block offset: with `x = 2^f`, `y = 3^f` and `D + x = y`,
`12 * C + 3 * (2x)^3 = 2 * (2x) * (3y) + 2 * (2x)^2 * (3y)`. -/
theorem monksBlock_identity (x y D : Nat) (hD : D + x = y) :
    12 * (x * (y + 2 * (x * D))) + 3 * ((2 * x) * ((2 * x) * (2 * x))) =
      2 * ((2 * x) * (3 * y)) + 2 * ((2 * x) * ((2 * x) * (3 * y))) := by
  subst hD
  grind

/-- If `X ≡ 1 (mod b)`, then `c * X ≡ c (mod b)`. -/
theorem mul_mod_of_mod_eq_one_right {X b : Nat} (hX : X % b = 1 % b) (c : Nat) :
    (c * X) % b = c % b := by
  rw [Nat.mul_comm]; exact mul_mod_of_mod_eq_one hX c

/-- **Monks' block adds `12⁻¹`:** if `2^(f+1) ≡ 1` and `3^(f+1) ≡ 1 (mod b)`, the offset `C`
of `monksBlock f` satisfies `12 * C ≡ 1 (mod b)`. -/
theorem twelve_mul_bernsteinOffset_monksBlock {f b : Nat} (h2 : 2 ^ (f + 1) % b = 1 % b)
    (h3 : 3 ^ (f + 1) % b = 1 % b) :
    12 * bernsteinOffset (monksBlock f) % b = 1 % b := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
  have hP : (2 * 2 ^ f) % b = 1 % b := by rw [← Nat.pow_succ']; exact h2
  have hQ : (3 * 3 ^ f) % b = 1 % b := by rw [← Nat.pow_succ']; exact h3
  have hPQ : (2 * 2 ^ f * (3 * 3 ^ f)) % b = 1 % b := by rw [mul_mod_of_mod_eq_one hP, hQ]
  have hPPQ : (2 * 2 ^ f * (2 * 2 ^ f * (3 * 3 ^ f))) % b = 1 % b := by
    rw [mul_mod_of_mod_eq_one hP, hPQ]
  have hPPP : (2 * 2 ^ f * (2 * 2 ^ f * (2 * 2 ^ f))) % b = 1 % b := by
    rw [mul_mod_of_mod_eq_one hP, mul_mod_of_mod_eq_one hP, hP]
  have hid := monksBlock_identity (2 ^ f) (3 ^ f) _ (bernsteinOffset_replicate_true f)
  rw [← bernsteinOffset_monksBlock] at hid
  apply add_const_mod_eq (c := 3 * (2 * 2 ^ f * (2 * 2 ^ f * (2 * 2 ^ f)))) hb
  rw [hid, Nat.add_mod, mul_mod_of_mod_eq_one_right hPQ, mul_mod_of_mod_eq_one_right hPPQ,
    Nat.add_mod 1, mul_mod_of_mod_eq_one_right hPPP, ← Nat.add_mod, ← Nat.add_mod]

/-! ### 4. Following the block -/

/-- **One block:** if the first `3f + 3` Terras steps of `n` follow `monksBlock f` and
`2^(f+1) ≡ 3^(f+1) ≡ 1 (mod b)`, then `12 * T^(3f+3)(n) ≡ 12 * n + 1 (mod b)`. -/
theorem twelve_mul_terrasIter_monksBlock {f b n : Nat} (h2 : 2 ^ (f + 1) % b = 1 % b)
    (h3 : 3 ^ (f + 1) % b = 1 % b) (hv : terrasParityVec (3 * f + 3) n = monksBlock f) :
    12 * terrasIter (3 * f + 3) n % b = (12 * n + 1) % b := by
  have h2l : 2 ^ (3 * f + 3) % b = 1 % b := by
    rw [show 3 * f + 3 = (f + 1) * 3 by omega]; exact pow_mul_mod_eq_one h2 3
  have h3l : 3 ^ countOnes (monksBlock f) % b = 1 % b := by rw [countOnes_monksBlock]; exact h3
  have hT := terrasIter_mod_of_parityVec hv h2l h3l
  rw [Nat.mul_mod, hT, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod,
    twelve_mul_bernsteinOffset_monksBlock h2 h3, ← Nat.add_mod]

/-- **`j` blocks:** if the `j` consecutive segments of length `3f + 3` of the orbit of `n` each
follow `monksBlock f`, and `2^(f+1) ≡ 3^(f+1) ≡ 1 (mod b)`, then
`12 * T^((3f+3) j)(n) ≡ 12 * n + j (mod b)`. Since `12` is a unit modulo `b` when `b` is coprime
to `6`, the end point can be put in any residue class by choosing `j`. -/
theorem twelve_mul_terrasIter_monksBlock_pow {f b n : Nat} (h2 : 2 ^ (f + 1) % b = 1 % b)
    (h3 : 3 ^ (f + 1) % b = 1 % b) (j : Nat)
    (hv : ∀ i, i < j →
      terrasParityVec (3 * f + 3) (terrasIter ((3 * f + 3) * i) n) = monksBlock f) :
    12 * terrasIter ((3 * f + 3) * j) n % b = (12 * n + j) % b := by
  induction j with
  | zero => simp [terrasIter]
  | succ j ih =>
    have hprev := ih (fun i hi => hv i (by omega))
    have hone := twelve_mul_terrasIter_monksBlock h2 h3 (hv j (by omega))
    rw [Nat.mul_succ, ← terrasIter_add, hone, Nat.add_mod, hprev, ← Nat.add_mod, Nat.add_assoc]

end SolveCollatz

end
