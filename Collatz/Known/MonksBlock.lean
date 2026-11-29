/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.MonksOrder
public import Collatz.Known.TerrasParity

/-!
# Every residue class contains a number following a given parity block (`STRUCT-003A`)

Monks (Proc. AMS 134, 2006) needs, for a modulus `b` coprime to `6`, an integer in each class
mod `b` whose first `L` Terras steps have a prescribed parity vector `w`.

Terras gives one class mod `2^L` per vector (`terrasVecWitness_spec`), and shifting by a multiple
of `2^L` keeps the vector (`terrasParityVec_mod_two_pow`). Since `2^L` is invertible mod `b`, the
shift can hit any class mod `b`.

* `exists_mul_two_pow_mod_eq`: for odd `b`, `2^L * q ≡ c (mod b)` has a solution `q`.
* `exists_class_with_parity_block`: the statement `STRUCT-003A` asks for, for odd `b`.
* `exists_class_with_parity_block_coprime_six`: the same for `b` coprime to `6`.
-/

@[expose] public section

namespace SolveCollatz

/-- **`2^L` is invertible modulo an odd `b`:** for `b > 0` coprime to `2` and any `c`, some `q`
has `2^L * q ≡ c (mod b)`. -/
theorem exists_mul_two_pow_mod_eq {b : Nat} (hb : 0 < b) (h2 : Nat.Coprime 2 b) (L c : Nat) :
    ∃ q, 2 ^ L * q % b = c % b := by
  obtain ⟨t, ht, hpow⟩ := exists_pow_mod_eq_one hb (Nat.Coprime.pow_left L h2)
  refine ⟨(2 ^ L) ^ (t - 1) * c, ?_⟩
  have hsplit : 2 ^ L * ((2 ^ L) ^ (t - 1) * c) = (2 ^ L) ^ t * c := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ']
    congr 2
    omega
  rw [hsplit, Nat.mul_mod, hpow, ← Nat.mul_mod, Nat.one_mul]

/-- **Parity block in every odd residue class (`STRUCT-003A`):** for `b > 0` coprime to `2`, a
parity vector `w` and any residue `r`, some `n` has `n % b = r % b` and its first `w.length`
Terras steps have parity vector `w`. -/
theorem exists_class_with_parity_block {b : Nat} (hb : 0 < b) (h2 : Nat.Coprime 2 b)
    (w : List Bool) (r : Nat) :
    ∃ n, n % b = r % b ∧ terrasParityVec w.length n = w := by
  obtain ⟨hlt, hvec⟩ := terrasVecWitness_spec w
  -- Add `(b - 1) * n0` so the target `r - n0` is a natural number.
  obtain ⟨q, hq⟩ := exists_mul_two_pow_mod_eq hb h2 w.length (r + (b - 1) * terrasVecWitness w)
  refine ⟨terrasVecWitness w + 2 ^ w.length * q, ?_, ?_⟩
  · have hb1 : b * terrasVecWitness w = terrasVecWitness w + (b - 1) * terrasVecWitness w := by
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hsum : terrasVecWitness w + (r + (b - 1) * terrasVecWitness w) =
        r + b * terrasVecWitness w := by omega
    rw [Nat.add_mod, hq, ← Nat.add_mod, hsum, Nat.add_mul_mod_self_left]
  · rw [(terrasParityVec_mod_two_pow w.length _ q).1, hvec]

/-- **Parity block in every class coprime to `6` (`STRUCT-003A`, Monks's form):** for `b > 0`
coprime to `6`, the same statement. -/
theorem exists_class_with_parity_block_coprime_six {b : Nat} (hb : 0 < b)
    (h6 : Nat.Coprime 6 b) (w : List Bool) (r : Nat) :
    ∃ n, n % b = r % b ∧ terrasParityVec w.length n = w :=
  exists_class_with_parity_block hb (Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) h6) w r

end SolveCollatz

end
