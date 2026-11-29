/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# A common period of `2` and `3` modulo `b` coprime to `6` (`STRUCT-003`, lemma 1)

K. M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture*,
Proc. Amer. Math. Soc. 134 (2006), 2861-2872, handles a difference `d` with a prime factor
`p ≥ 5` by a parity block that acts as `x ↦ x + 12⁻¹ (mod b)` (`MonksBlockShift.lean`),
where `b` is the part of `d` coprime to `6`. That block needs an `f` with `2^(f+1) ≡ 1` and `3^(f+1) ≡ 1 (mod b)`.
Mathlib gets this from `orderOf`; this file proves it in Lean core.

* `exists_lt_eq_of_forall_lt`: pigeonhole, two of `g 0, ..., g b` agree when every `g i < b`.
* `exists_pow_mod_eq_one`: for `a` coprime to `b > 0`, some positive power of `a` is `1 mod b`.
* `exists_common_period`: one `P > 0` with `2^(P*j) ≡ 3^(P*j) ≡ 1 (mod b)` for every `j`,
  so the `f` in Monks' block can be taken as large as needed.
* `exists_two_three_pow_mod_eq_one`: the statement in the form `STRUCT-003` asks for.

The remaining piece of `STRUCT-003`, that every class contains an integer realising the
block (3-adic admissibility), is not done here.
-/

public section

namespace SolveCollatz

/-- **Pigeonhole for residues:** if every `g i` is below `b`, then two of the `b + 1` values
`g 0, ..., g b` coincide. -/
theorem exists_lt_eq_of_forall_lt (g : Nat → Nat) (b : Nat) (hg : ∀ i, g i < b) :
    ∃ i j, i < j ∧ j ≤ b ∧ g i = g j := by
  apply Classical.byContradiction
  intro hne
  have hnd : ((List.range (b + 1)).map g).Nodup := by
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem ?_)
    intro i j _ hj hij hgij
    rw [List.mem_range] at hj
    exact hne ⟨i, j, hij, by omega, hgij⟩
  have hsub : (List.range (b + 1)).map g ⊆ List.range b := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (hg i)
  have hlen := hnd.length_le_of_subset hsub
  rw [List.length_map, List.length_range, List.length_range] at hlen
  omega

/-- If `b ∣ x - 1` and `1 ≤ x`, then `x ≡ 1 (mod b)`. -/
theorem mod_eq_one_of_dvd_sub_one {x b : Nat} (hx : 1 ≤ x) (h : b ∣ x - 1) :
    x % b = 1 % b := by
  obtain ⟨c, hc⟩ := h
  rw [show x = 1 + b * c by omega, Nat.add_mul_mod_self_left]

/-- **Multiplicative order exists:** if `a` is coprime to `b > 0`, then some positive power of
`a` is `1` modulo `b`. -/
theorem exists_pow_mod_eq_one {a b : Nat} (hb : 0 < b) (hab : Nat.Coprime a b) :
    ∃ t, 0 < t ∧ a ^ t % b = 1 % b := by
  by_cases ha : a = 0
  · subst ha
    have hb1 : b = 1 := Nat.coprime_zero_left b |>.1 hab
    exact ⟨1, by decide, by rw [hb1]⟩
  obtain ⟨i, j, hij, -, he⟩ :=
    exists_lt_eq_of_forall_lt (fun i => a ^ i % b) b (fun _ => Nat.mod_lt _ hb)
  refine ⟨j - i, by omega, ?_⟩
  have hj : a ^ j = a ^ i * a ^ (j - i) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 1 ≤ a ^ (j - i) := Nat.pow_pos (by omega)
  have hdvd : b ∣ a ^ i * (a ^ (j - i) - 1) := by
    rw [Nat.mul_sub_one, ← hj]
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
  exact mod_eq_one_of_dvd_sub_one hpos
    ((Nat.Coprime.pow_left i hab).symm.dvd_of_dvd_mul_left hdvd)

/-- If `a^t ≡ 1 (mod b)`, then `a^(t * s) ≡ 1 (mod b)` for every `s`. -/
theorem pow_mul_mod_eq_one {a b t : Nat} (h : a ^ t % b = 1 % b) (s : Nat) :
    a ^ (t * s) % b = 1 % b := by
  rw [Nat.pow_mul, Nat.pow_mod, h, ← Nat.pow_mod, Nat.one_pow]

/-- **Common period of `2` and `3` modulo `b`:** if `b > 0` is coprime to `6`, there is `P > 0`
with `2^(P * j) ≡ 1` and `3^(P * j) ≡ 1 (mod b)` for every `j`. -/
theorem exists_common_period {b : Nat} (hb : 0 < b) (h6 : Nat.Coprime 6 b) :
    ∃ P, 0 < P ∧ ∀ j, 2 ^ (P * j) % b = 1 % b ∧ 3 ^ (P * j) % b = 1 % b := by
  obtain ⟨s, hs, h2⟩ :=
    exists_pow_mod_eq_one hb (Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) h6)
  obtain ⟨t, ht, h3⟩ :=
    exists_pow_mod_eq_one hb (Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) h6)
  refine ⟨s * t, Nat.mul_pos hs ht, fun j => ⟨?_, ?_⟩⟩
  · rw [Nat.mul_assoc]; exact pow_mul_mod_eq_one h2 _
  · rw [Nat.mul_comm s t, Nat.mul_assoc]; exact pow_mul_mod_eq_one h3 _

/-- **Monks' block exponent (`STRUCT-003`, lemma 1):** if `b > 0` is coprime to `6`, then for
every bound `B` some `f ≥ B` has `2^(f+1) ≡ 1` and `3^(f+1) ≡ 1 (mod b)`. -/
theorem exists_two_three_pow_mod_eq_one {b : Nat} (hb : 0 < b) (h6 : Nat.Coprime 6 b)
    (B : Nat) : ∃ f, B ≤ f ∧ 2 ^ (f + 1) % b = 1 % b ∧ 3 ^ (f + 1) % b = 1 % b := by
  obtain ⟨P, hP, hper⟩ := exists_common_period hb h6
  refine ⟨P * (B + 1) - 1, ?_, ?_⟩
  · have : B + 1 ≤ P * (B + 1) := Nat.le_mul_of_pos_left _ hP
    omega
  · have hf : P * (B + 1) - 1 + 1 = P * (B + 1) := by
      have : 1 ≤ P * (B + 1) := Nat.mul_pos hP (by omega)
      omega
    rw [hf]
    exact hper (B + 1)

end SolveCollatz
