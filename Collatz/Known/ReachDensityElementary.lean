/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Core.Syracuse

/-!
# An unconditional lower bound `#{n ≤ x : n reaches 1} ≥ x^(2/9)` (`DENS-001`, first step)

The `REACH-DENSITY` statement is proved here with exponent `2/9` and no hypothesis
(`reach_density_2_9`). This is far below Krasikov's `3/7` and Krasikov-Lagarias's `0.84`; it is
the binary-tree argument behind the first bound of this shape (Crandall, Math. Comp. 32, 1978;
his exponent was not compared with this one).

Call `m` *good* when it is odd and not divisible by `3`. An odd `c` with `3 * c + 1 = 2^b * m`
is a Syracuse predecessor of `m`. As `b` runs over the exponents of the right parity,
`2^b * m` runs through the residues `1, 4, 7` modulo `9`, and the predecessor is good unless the
residue is `1`. So every good `m` has two good predecessors with `b ≤ 6`, which are below `22 * m`:

* `predA m`, `predB m`: the two predecessors, chosen by `m % 18`.
* `reachLevel D`: the `2^D` numbers obtained from `1` by `D` choices of `predA` or `predB`.
  They are distinct (`reachLevel_nodup`, because `syracuseStep` undoes both maps), at most `22^D`
  (`reachLevel_le`) and reach `1` (`reachLevel_reaches`).
* `reach_density_2_9`: for `22^D ≤ x < 22^(D+1)` the list `reachLevel D` has `2^D` elements and
  `x^2 < 484^(D+1) ≤ 512^D = (2^D)^9` once `D ≥ 110`.

The exponent of this construction is at most `log 2 / log (64/3) ≈ 0.2266`: all `2^D` leaves are
taken at the same depth. Counting leaves by size instead of depth, or using the predecessor
classes modulo `3^k` as Krasikov does, is what `DENS-001` still asks for.
-/

public section

namespace SolveCollatz

/-! ### 1. Two good predecessors of a good number -/

/-- `m` is *good*: odd and not divisible by `3`, so that it has Syracuse predecessors. -/
def GoodResidue (m : Nat) : Prop := m % 2 = 1 ∧ m % 3 ≠ 0

/-- First good Syracuse predecessor of a good `m`: `(2^b * m - 1) / 3` with the smallest `b` for
which this is good, chosen by `m % 18`
(`b = 2, 3, 4, 1, 2, 1` for `m % 18 = 1, 5, 7, 11, 13, 17`). -/
def predA (m : Nat) : Nat :=
  if m % 18 = 1 then (4 * m - 1) / 3
  else if m % 18 = 5 then (8 * m - 1) / 3
  else if m % 18 = 7 then (16 * m - 1) / 3
  else if m % 18 = 11 then (2 * m - 1) / 3
  else if m % 18 = 13 then (4 * m - 1) / 3
  else (2 * m - 1) / 3

/-- Second good Syracuse predecessor of a good `m`, with the next `b` that works
(`b = 4, 5, 6, 3, 6, 5` for `m % 18 = 1, 5, 7, 11, 13, 17`). -/
def predB (m : Nat) : Nat :=
  if m % 18 = 1 then (16 * m - 1) / 3
  else if m % 18 = 5 then (32 * m - 1) / 3
  else if m % 18 = 7 then (64 * m - 1) / 3
  else if m % 18 = 11 then (8 * m - 1) / 3
  else if m % 18 = 13 then (64 * m - 1) / 3
  else (32 * m - 1) / 3

/-- A good number is `1, 5, 7, 11, 13` or `17` modulo `18`. -/
theorem GoodResidue.mod_eighteen {m : Nat} (hm : GoodResidue m) :
    m % 18 = 1 ∨ m % 18 = 5 ∨ m % 18 = 7 ∨ m % 18 = 11 ∨ m % 18 = 13 ∨ m % 18 = 17 := by
  obtain ⟨h2, h3⟩ := hm
  omega

/-- `1` is good. -/
theorem goodResidue_one : GoodResidue 1 := ⟨by decide, by decide⟩

/-- **`predA` is a good predecessor:** for good `m`, `predA m` is good, at most `22 * m`, and
`3 * predA m + 1 = m * 2^b` for some `b`. -/
theorem predA_spec {m : Nat} (hm : GoodResidue m) :
    GoodResidue (predA m) ∧ predA m ≤ 22 * m ∧ ∃ b, 3 * predA m + 1 = m * 2 ^ b := by
  unfold GoodResidue
  rcases hm.mod_eighteen with h | h | h | h | h | h
  · refine ⟨?_, ?_, 2, ?_⟩ <;> simp +decide only [predA, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 3, ?_⟩ <;> simp +decide only [predA, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 4, ?_⟩ <;> simp +decide only [predA, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 1, ?_⟩ <;> simp +decide only [predA, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 2, ?_⟩ <;> simp +decide only [predA, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 1, ?_⟩ <;> simp +decide only [predA, h, ↓reduceIte] <;> omega

/-- **`predB` is a good predecessor:** for good `m`, `predB m` is good, at most `22 * m`, and
`3 * predB m + 1 = m * 2^b` for some `b`. -/
theorem predB_spec {m : Nat} (hm : GoodResidue m) :
    GoodResidue (predB m) ∧ predB m ≤ 22 * m ∧ ∃ b, 3 * predB m + 1 = m * 2 ^ b := by
  unfold GoodResidue
  rcases hm.mod_eighteen with h | h | h | h | h | h
  · refine ⟨?_, ?_, 4, ?_⟩ <;> simp +decide only [predB, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 5, ?_⟩ <;> simp +decide only [predB, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 6, ?_⟩ <;> simp +decide only [predB, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 3, ?_⟩ <;> simp +decide only [predB, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 6, ?_⟩ <;> simp +decide only [predB, h, ↓reduceIte] <;> omega
  · refine ⟨?_, ?_, 5, ?_⟩ <;> simp +decide only [predB, h, ↓reduceIte] <;> omega

/-- The two predecessors of a good `m` are different: `predA m < predB m`. -/
theorem predA_lt_predB {m : Nat} (hm : GoodResidue m) : predA m < predB m := by
  rcases hm.mod_eighteen with h | h | h | h | h | h <;>
    simp +decide only [predA, predB, h, ↓reduceIte] <;> omega

/-- If `c` is odd-step predecessor data, `3 * c + 1 = m * 2^b` with `m` odd, then one Syracuse
step takes `c` to `m`. -/
theorem syracuseStep_of_eq {c m b : Nat} (hm : m % 2 = 1) (h : 3 * c + 1 = m * 2 ^ b) :
    syracuseStep c = m := by
  rw [syracuseStep, h]
  exact oddPart_mul_two_pow_eq hm b

/-- If `c` is odd and `3 * c + 1 = m * 2^b`, then `b + 1` Collatz steps take `c` to `m`. -/
theorem collatzIter_of_eq {c m b : Nat} (hc : c % 2 = 1) (h : 3 * c + 1 = m * 2 ^ b) :
    collatzIter (b + 1) c = m := by
  have hstep : collatzStep c = m * 2 ^ b := by
    unfold collatzStep
    split
    · omega
    · exact h
  rw [collatzIter, hstep]
  exact collatzIter_mul_two_pow m b

/-- `syracuseStep` undoes `predA` on good numbers. -/
theorem syracuseStep_predA {m : Nat} (hm : GoodResidue m) : syracuseStep (predA m) = m := by
  obtain ⟨-, -, b, hb⟩ := predA_spec hm
  exact syracuseStep_of_eq hm.1 hb

/-- `syracuseStep` undoes `predB` on good numbers. -/
theorem syracuseStep_predB {m : Nat} (hm : GoodResidue m) : syracuseStep (predB m) = m := by
  obtain ⟨-, -, b, hb⟩ := predB_spec hm
  exact syracuseStep_of_eq hm.1 hb

/-- If a good `m` reaches `1`, so does `predA m`. -/
theorem reaches_predA {m : Nat} (hm : GoodResidue m) (h : ∃ t, collatzIter t m = 1) :
    ∃ t, collatzIter t (predA m) = 1 := by
  obtain ⟨hg, -, b, hb⟩ := predA_spec hm
  obtain ⟨t, ht⟩ := h
  exact ⟨b + 1 + t, by rw [← collatzIter_add, collatzIter_of_eq hg.1 hb, ht]⟩

/-- If a good `m` reaches `1`, so does `predB m`. -/
theorem reaches_predB {m : Nat} (hm : GoodResidue m) (h : ∃ t, collatzIter t m = 1) :
    ∃ t, collatzIter t (predB m) = 1 := by
  obtain ⟨hg, -, b, hb⟩ := predB_spec hm
  obtain ⟨t, ht⟩ := h
  exact ⟨b + 1 + t, by rw [← collatzIter_add, collatzIter_of_eq hg.1 hb, ht]⟩

/-! ### 2. The levels of the predecessor tree -/

/-- The numbers obtained from `1` by `D` successive choices of `predA` or `predB`. -/
def reachLevel : Nat → List Nat
  | 0 => [1]
  | D + 1 => (reachLevel D).map predA ++ (reachLevel D).map predB

/-- Level `D` has `2^D` entries. -/
theorem reachLevel_length (D : Nat) : (reachLevel D).length = 2 ^ D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [reachLevel, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

/-- A member of level `D + 1` is `predA m` or `predB m` for some `m` in level `D`. -/
theorem mem_reachLevel_succ {D n : Nat} (hn : n ∈ reachLevel (D + 1)) :
    ∃ m, m ∈ reachLevel D ∧ (n = predA m ∨ n = predB m) := by
  rw [reachLevel, List.mem_append, List.mem_map, List.mem_map] at hn
  rcases hn with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact ⟨m, hm, Or.inl rfl⟩
  · exact ⟨m, hm, Or.inr rfl⟩

/-- Every member of every level is good. -/
theorem reachLevel_good (D : Nat) : ∀ n, n ∈ reachLevel D → GoodResidue n := by
  induction D with
  | zero =>
    intro n hn
    rw [reachLevel, List.mem_singleton] at hn
    exact hn ▸ goodResidue_one
  | succ D ih =>
    intro n hn
    obtain ⟨m, hm, rfl | rfl⟩ := mem_reachLevel_succ hn
    · exact (predA_spec (ih m hm)).1
    · exact (predB_spec (ih m hm)).1

/-- Every member of level `D` is at most `22^D`. -/
theorem reachLevel_le (D : Nat) : ∀ n, n ∈ reachLevel D → n ≤ 22 ^ D := by
  induction D with
  | zero =>
    intro n hn
    rw [reachLevel, List.mem_singleton] at hn
    exact Nat.le_of_eq hn
  | succ D ih =>
    intro n hn
    obtain ⟨m, hm, rfl | rfl⟩ := mem_reachLevel_succ hn
    · have h := (predA_spec (reachLevel_good D m hm)).2.1
      have := ih m hm
      rw [Nat.pow_succ]
      omega
    · have h := (predB_spec (reachLevel_good D m hm)).2.1
      have := ih m hm
      rw [Nat.pow_succ]
      omega

/-- Every member of every level reaches `1`. -/
theorem reachLevel_reaches (D : Nat) : ∀ n, n ∈ reachLevel D → ∃ t, collatzIter t n = 1 := by
  induction D with
  | zero =>
    intro n hn
    rw [reachLevel, List.mem_singleton] at hn
    exact ⟨0, hn⟩
  | succ D ih =>
    intro n hn
    obtain ⟨m, hm, rfl | rfl⟩ := mem_reachLevel_succ hn
    · exact reaches_predA (reachLevel_good D m hm) (ih m hm)
    · exact reaches_predB (reachLevel_good D m hm) (ih m hm)

/-- A map with a left inverse on a duplicate-free list gives a duplicate-free list. -/
theorem nodup_map_of_leftInverse {l : List Nat} {f g : Nat → Nat} (hl : l.Nodup)
    (hg : ∀ m, m ∈ l → g (f m) = m) : (l.map f).Nodup := by
  refine List.pairwise_map.2 (hl.imp_of_mem ?_)
  intro a b ha hb hab hfab
  exact hab (by rw [← hg a ha, ← hg b hb, hfab])

/-- **The levels have no repeats:** two different choice sequences of the same length give
different numbers, because `syracuseStep` undoes both `predA` and `predB`. -/
theorem reachLevel_nodup (D : Nat) : (reachLevel D).Nodup := by
  induction D with
  | zero => exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ D ih =>
    have hgood := reachLevel_good D
    rw [reachLevel]
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_leftInverse ih (fun m hm => syracuseStep_predA (hgood m hm))
    · exact nodup_map_of_leftInverse ih (fun m hm => syracuseStep_predB (hgood m hm))
    · intro x hx y hy hxy
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hy
      have hmm : m = m' := by
        rw [← syracuseStep_predA (hgood m hm), hxy, syracuseStep_predB (hgood m' hm')]
      subst hmm
      exact Nat.lt_irrefl _ (hxy ▸ predA_lt_predB (hgood m hm))

/-! ### 3. The density statement -/

/-- Every `x ≥ 1` below `22^(D+1)` lies in a window `22^E ≤ x < 22^(E+1)`. -/
theorem exists_pow_window (D x : Nat) (hx : 1 ≤ x) (hlt : x < 22 ^ (D + 1)) :
    ∃ E, 22 ^ E ≤ x ∧ x < 22 ^ (E + 1) := by
  induction D with
  | zero => exact ⟨0, hx, hlt⟩
  | succ D ih =>
    by_cases h : x < 22 ^ (D + 1)
    · exact ih h
    · exact ⟨D + 1, Nat.le_of_not_lt h, hlt⟩

/-- `484^(D+1) ≤ 512^D` for `D ≥ 110`: this is where `22^2 < 2^9` beats the lost factor. -/
theorem pow_484_le_pow_512 (D : Nat) (hD : 110 ≤ D) : 484 ^ (D + 1) ≤ 512 ^ D := by
  obtain ⟨j, rfl⟩ : ∃ j, D = 110 + j := ⟨D - 110, by omega⟩
  clear hD
  induction j with
  | zero => decide
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.pow_succ 484, Nat.pow_succ 512]
    omega

/-- **Unconditional `x^(2/9)` lower bound (`REACH-DENSITY` with `p / q = 2 / 9`):** for every
`x ≥ 22^110` there is a duplicate-free list `S` of numbers `≤ x` that reach `1` with
`x^2 ≤ S.length^9`. -/
theorem reach_density_2_9 : ∃ x₀, ∀ x ≥ x₀, ∃ S : List Nat, S.Nodup ∧
    (∀ n ∈ S, n ≤ x ∧ ∃ t, collatzIter t n = 1) ∧ x ^ 2 ≤ S.length ^ 9 := by
  refine ⟨22 ^ 110, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := Nat.le_trans (Nat.pow_pos (by decide)) hx
  obtain ⟨D, hlo, hhi⟩ := exists_pow_window x x hx1
    (Nat.lt_trans (Nat.lt_pow_self (by decide : 1 < 22)) (Nat.pow_lt_pow_right (by decide)
      (Nat.lt_succ_self x)))
  have hD : 110 ≤ D := by
    apply Classical.byContradiction
    intro hlt
    have : 22 ^ (D + 1) ≤ 22 ^ 110 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨reachLevel D, reachLevel_nodup D, fun n hn => ⟨?_, reachLevel_reaches D n hn⟩, ?_⟩
  · exact Nat.le_trans (reachLevel_le D n hn) hlo
  · rw [reachLevel_length, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    have h1 : x ^ 2 ≤ (22 ^ (D + 1)) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hhi) 2
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul] at h1
    exact Nat.le_trans h1 (pow_484_le_pow_512 D hD)

end SolveCollatz

end
