/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Disprove.RunCert
public import Collatz.Known.MonksBlockShift

/-!
# Repeated-block orbit certificates by affine squaring (`DISPROVE-007`, part a)

`Collatz.Disprove.RunCert` spends one kernel round per run. Here a block of runs repeated `r` times
costs `O(log r)` multiplications, and a whole orbit segment is checked by one divisibility test.

A parity vector `w` of length `L` with `k` odd steps and offset `c = bernsteinOffset w` acts as
`n ↦ (3^k * n + c) / 2^L` (`terrasIter_affine`). The map alone does not show that the orbit
follows `w`; the congruence `2^L ∣ 3^k * n + c` does, because exactly one residue mod `2^L`
satisfies it and the Bernstein residue of `w` is that residue (`terrasParityVec_of_dvd`).

* `AffBlock` stores `(k, c, L)`. `AffBlock.comp` composes two blocks (`bernsteinOffset_append`),
  and `AffBlock.pow` raises a block to the `r`-th power by squaring.
* `segAff` turns a list of `(runs, r)` pairs into one `AffBlock`; `segCheck segs n m` tests
  `2^L ∣ 3^k * n + c` and `(3^k * n + c) / 2^L = m`.
* Soundness: `terrasIter_of_segCheck`, `terrasIter (segLen segs) n = m`, where `segLen` adds
  `r * runsLen runs` over the pairs. `terrasIter_of_segCheck_eq` is the form that glues with
  `terrasIter_trans_eq`.

This cannot shorten a cycle certificate: a cycle whose vector is a repeated block is the cycle of
the block (`vecCycleCheck_of_repeatVec`). It is for long orbit segments that repeat a block, such
as `4^r + 1 ↦ 3^r + 1` after `r` copies of one odd and one even step.

Measured (one core, `decide +kernel`, time added to the file check): `4^r + 1 ↦ 3^r + 1` with
`r = 10^6` (`2 * 10^6` Terras steps) takes about `0.2 s`; `runsCheck` needs `3 s` for the same
segment at `r = 20000`. At `r = 10^7` the kernel refuses to evaluate `Nat.pow`, whose result would
exceed its maximum numeral size, so segments stop at about `10^7` bits. On an orbit with typical
parities there is nothing to repeat and the gain is gone: the orbit of `2^2000 - 1` to `1` as one
block of `3887` runs takes about `2.4 s`, against `1.5 s` with `runsCheck`.
-/

@[expose] public section

namespace SolveCollatz.Disprove

/-! ### 1. A congruence that forces the parity vector -/

/-- **The congruence fixes the parity vector:** if `2^|w|` divides `3^k * n + bernsteinOffset w`
with `k = countOnes w`, then the first `|w|` Terras steps of `n` have parity vector `w`. -/
theorem terrasParityVec_of_dvd {w : List Bool} {n : Nat}
    (h : (3 ^ countOnes w * n + bernsteinOffset w) % 2 ^ w.length = 0) :
    terrasParityVec w.length n = w := by
  have hmod : (3 ^ countOnes w * (n % 2 ^ w.length) + bernsteinOffset w) % 2 ^ w.length = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, h]
  have heq := bernstein_unique (Nat.mod_lt n (Nat.two_pow_pos _)) (bernsteinResidue_lt w) hmod
    (bernsteinResidue_dvd w)
  rw [← terrasParityVec_mod_eq, heq, terrasParityVec_bernsteinResidue]

/-- **Following `w` by divisibility:** if `2^|w|` divides `3^k * n + c` (with `k` and `c` the odd
count and offset of `w`), then `|w|` Terras steps send `n` to `(3^k * n + c) / 2^|w|`. -/
theorem terrasIter_of_dvd {w : List Bool} {n : Nat}
    (h : (3 ^ countOnes w * n + bernsteinOffset w) % 2 ^ w.length = 0) :
    terrasIter w.length n = (3 ^ countOnes w * n + bernsteinOffset w) / 2 ^ w.length := by
  have haff := terrasIter_affine w.length n
  rw [terrasParityVec_of_dvd h] at haff
  rw [← haff, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

/-! ### 2. Affine blocks and their composition -/

/-- The affine action of a parity block: `odd` odd steps, offset `off` and length `len`, acting
as `n ↦ (3^odd * n + off) / 2^len` on the numbers that follow the block. -/
structure AffBlock where
  /-- Number of odd steps `k`. -/
  odd : Nat
  /-- The offset `bernsteinOffset` of the block. -/
  off : Nat
  /-- Number of Terras steps `L`. -/
  len : Nat

/-- The empty block. -/
def AffBlock.unit : AffBlock := ⟨0, 0, 0⟩

/-- `s` followed by `t`: `(k_s + k_t, 3^(k_t) * c_s + 2^(L_s) * c_t, L_s + L_t)`. -/
def AffBlock.comp (s t : AffBlock) : AffBlock :=
  ⟨s.odd + t.odd, 3 ^ t.odd * s.off + 2 ^ s.len * t.off, s.len + t.len⟩

/-- `t` is the affine block of the parity vector `w`. -/
def AffBlock.Realizes (t : AffBlock) (w : List Bool) : Prop :=
  countOnes w = t.odd ∧ bernsteinOffset w = t.off ∧ w.length = t.len

/-- The empty block is the block of the empty vector. -/
theorem AffBlock.realizes_unit : AffBlock.unit.Realizes [] := ⟨rfl, rfl, rfl⟩

/-- Composition of blocks is concatenation of vectors. -/
theorem AffBlock.realizes_comp {s t : AffBlock} {u w : List Bool} (hs : s.Realizes u)
    (ht : t.Realizes w) : (s.comp t).Realizes (u ++ w) := by
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨ht1, ht2, ht3⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · rw [countOnes_append, hs1, ht1]; rfl
  · rw [bernsteinOffset_append, hs2, ht2, ht1, hs3]; rfl
  · rw [List.length_append, hs3, ht3]; rfl

/-- `t^r` by squaring, with `fuel` bounding the recursion depth (`r < 2^fuel` suffices). -/
def AffBlock.pow : Nat → AffBlock → Nat → AffBlock
  | 0, _, _ => AffBlock.unit
  | fuel + 1, t, r =>
    if r = 0 then AffBlock.unit
    else if r % 2 = 1 then t.comp (AffBlock.pow fuel (t.comp t) (r / 2))
    else AffBlock.pow fuel (t.comp t) (r / 2)

/-- A power of a realized block is realized by some vector. -/
theorem AffBlock.realizes_pow {t : AffBlock} {w : List Bool} (fuel r : Nat)
    (ht : t.Realizes w) : ∃ w', (AffBlock.pow fuel t r).Realizes w' := by
  induction fuel generalizing t w r with
  | zero => exact ⟨[], AffBlock.realizes_unit⟩
  | succ fuel ih =>
    obtain ⟨w', hw'⟩ := ih (r / 2) (AffBlock.realizes_comp ht ht)
    simp only [AffBlock.pow]
    split
    · exact ⟨[], AffBlock.realizes_unit⟩
    · split
      · exact ⟨w ++ w', AffBlock.realizes_comp ht hw'⟩
      · exact ⟨w', hw'⟩

/-- The power `t^r` has length `r * L` when `r < 2^fuel`. -/
theorem AffBlock.len_pow (fuel : Nat) (t : AffBlock) (r : Nat) (hr : r < 2 ^ fuel) :
    (AffBlock.pow fuel t r).len = r * t.len := by
  induction fuel generalizing t r with
  | zero =>
    rw [Nat.pow_zero] at hr
    rw [show r = 0 by omega, Nat.zero_mul]
    rfl
  | succ fuel ih =>
    have hr2 : r / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hr; omega
    have hlen : (AffBlock.pow fuel (t.comp t) (r / 2)).len = r / 2 * (t.len + t.len) :=
      ih (t.comp t) (r / 2) hr2
    simp only [AffBlock.pow]
    split
    · subst_vars; simp [AffBlock.unit]
    · split
      · show t.len + (AffBlock.pow fuel (t.comp t) (r / 2)).len = r * t.len
        rw [hlen, show r * t.len = (2 * (r / 2) + 1) * t.len by congr 1; omega]
        generalize r / 2 = q
        grind
      · rw [hlen, show r * t.len = 2 * (r / 2) * t.len by congr 1; omega]
        generalize r / 2 = q
        grind

/-! ### 3. Blocks of runs and segments -/

/-- The block of one run: `a` odd steps then `b` even steps, with offset `3^a - 2^a`. -/
def runAff (a b : Nat) : AffBlock := ⟨a, 3 ^ a - 2 ^ a, a + b⟩

/-- `runAff a b` is the block of `1^a 0^b`. -/
theorem realizes_runAff (a b : Nat) :
    (runAff a b).Realizes (List.replicate a true ++ List.replicate b false) := by
  have hoff := bernsteinOffset_replicate_true a
  refine ⟨?_, ?_, ?_⟩
  · rw [countOnes_append, countOnes_replicate_true, countOnes_replicate_false]; rfl
  · rw [bernsteinOffset_append, bernsteinOffset_replicate_false, countOnes_replicate_false]
    show 3 ^ 0 * bernsteinOffset (List.replicate a true) + 2 ^ _ * 0 = 3 ^ a - 2 ^ a
    omega
  · simp [runAff]

/-- The block of a list of runs `(a, b)`, as in `runsCheck`. -/
def runsAff : List (Nat × Nat) → AffBlock
  | [] => AffBlock.unit
  | r :: rs => (runAff r.1 r.2).comp (runsAff rs)

/-- A list of runs is realized by some vector. -/
theorem realizes_runsAff (rs : List (Nat × Nat)) : ∃ w, (runsAff rs).Realizes w := by
  induction rs with
  | nil => exact ⟨[], AffBlock.realizes_unit⟩
  | cons r rs ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, AffBlock.realizes_comp (realizes_runAff r.1 r.2) hw⟩

/-- The block of a list of runs has length `runsLen rs`. -/
theorem len_runsAff (rs : List (Nat × Nat)) : (runsAff rs).len = runsLen rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [runsAff, AffBlock.comp, runAff, runsLen, ih]

/-- The block of a segment list: each pair `(rs, r)` is the runs `rs` repeated `r` times. -/
def segAff : List (List (Nat × Nat) × Nat) → AffBlock
  | [] => AffBlock.unit
  | s :: ss => (AffBlock.pow s.2 (runsAff s.1) s.2).comp (segAff ss)

/-- Number of Terras steps in a segment list: the sum of `r * runsLen rs`. -/
def segLen : List (List (Nat × Nat) × Nat) → Nat
  | [] => 0
  | s :: ss => s.2 * runsLen s.1 + segLen ss

/-- A segment list is realized by some vector. -/
theorem realizes_segAff (ss : List (List (Nat × Nat) × Nat)) : ∃ w, (segAff ss).Realizes w := by
  induction ss with
  | nil => exact ⟨[], AffBlock.realizes_unit⟩
  | cons s ss ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨u, hu⟩ := realizes_runsAff s.1
    obtain ⟨u', hu'⟩ := AffBlock.realizes_pow s.2 s.2 hu
    exact ⟨_, AffBlock.realizes_comp hu' hw⟩

/-- The block of a segment list has length `segLen ss`. -/
theorem len_segAff (ss : List (List (Nat × Nat) × Nat)) : (segAff ss).len = segLen ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [segAff, AffBlock.comp, segLen, ih,
      AffBlock.len_pow s.2 _ s.2 Nat.lt_two_pow_self, len_runsAff]

/-! ### 4. The check -/

/-- One affine test: `2^L` divides `3^k * n + c` and the quotient is `m`. -/
def affCheck (t : AffBlock) (n m : Nat) : Bool :=
  and (Nat.beq ((3 ^ t.odd * n + t.off) % 2 ^ t.len) 0)
    (Nat.beq ((3 ^ t.odd * n + t.off) / 2 ^ t.len) m)

/-- Soundness of `affCheck` for a realized block: `L` Terras steps send `n` to `m`. -/
theorem terrasIter_of_affCheck {t : AffBlock} {w : List Bool} (hw : t.Realizes w) {n m : Nat}
    (h : affCheck t n m = true) : terrasIter t.len n = m := by
  obtain ⟨h1, h2, h3⟩ := hw
  have h' : (Nat.beq ((3 ^ t.odd * n + t.off) % 2 ^ t.len) 0 &&
      Nat.beq ((3 ^ t.odd * n + t.off) / 2 ^ t.len) m) = true := h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h'
  rw [← h1, ← h2, ← h3] at h'
  rw [← h3, terrasIter_of_dvd h'.1, h'.2]

/-- Segment check: the orbit of `n` follows each block the given number of times and ends at
`m`. -/
def segCheck (ss : List (List (Nat × Nat) × Nat)) (n m : Nat) : Bool := affCheck (segAff ss) n m

/-- **Soundness of `segCheck`:** the Terras orbit of `n` is at `m` after `segLen ss` steps. -/
theorem terrasIter_of_segCheck {ss : List (List (Nat × Nat) × Nat)} {n m : Nat}
    (h : segCheck ss n m = true) : terrasIter (segLen ss) n = m := by
  obtain ⟨w, hw⟩ := realizes_segAff ss
  rw [← len_segAff]
  exact terrasIter_of_affCheck hw h

/-- `segCheck` with the step count written as one number, for gluing segments with
`terrasIter_trans_eq`. -/
theorem terrasIter_of_segCheck_eq {ss : List (List (Nat × Nat) × Nat)} {n m t : Nat}
    (h : segCheck ss n m = true) (ht : segLen ss = t) : terrasIter t n = m :=
  ht ▸ terrasIter_of_segCheck h

/-! ### 5. Smoke tests -/

/-- `27 → 1` in `70` Terras steps: the runs of `RunCert`'s test as one block, checked once. -/
example : segCheck [([(2, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 2), (3, 1), (2, 1),
    (6, 2), (4, 3), (1, 1), (1, 1), (1, 3), (1, 2), (3, 4), (1, 3)], 1)] 27 1 = true := by
  decide +kernel

/-- `4^r + 1` follows one odd and one even step `r` times and ends at `3^r + 1`; here
`r = 100000`, so `200000` Terras steps. -/
example : segCheck [([(1, 1)], 100000)] (4 ^ 100000 + 1) (3 ^ 100000 + 1) = true := by
  decide +kernel

/-- `8^r * q - 5` follows two odd and one even step `r` times and ends at `9^r * q - 5`. -/
example : segCheck [([(2, 1)], 5000)] (8 ^ 5000 * 7 - 5) (9 ^ 5000 * 7 - 5) = true := by
  decide +kernel

/-- Blocks and repeats mix: `2^10 - 1` runs `10` odd steps, then `[(1, 1)]` cannot follow. -/
example : segCheck [([(10, 0)], 1), ([(1, 1)], 3)] (2 ^ 10 - 1) 0 = false := by decide +kernel

/-- A wrong end point is caught. -/
example : segCheck [([(1, 1)], 1000)] (4 ^ 1000 + 1) (3 ^ 1000 + 2) = false := by decide +kernel

end SolveCollatz.Disprove

end
