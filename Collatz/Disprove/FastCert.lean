/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.EliahouLifted

/-!
# Kernel-fast cycle certificates (`DISPROVE-004`)

`NontrivialCycleCert` in `Collatz.Disprove.Cert` asks for a proof of
`collatzIter period start = start`. The kernel evaluates `collatzIter` lazily, so `decide +kernel`
on it fails with deep recursion near `10^4` steps, and plain `decide` fails at `111` steps. Every
non-trivial cycle has more than `40328` steps (`collatzCycle_length_ge_40328`), so that field can
never be filled for a real cycle. This file gives a checker that can.

* A cycle through `n > 4` never visits `1`: after `1` the orbit stays in `{1, 2, 4}` and could
  not return to `n` (`collatzIter_ne_one_of_cycle`). So no separate pass for `1` is needed.
* The orbit runs on the Terras map `T`, in blocks of `K` steps. By the congruence law
  (`terrasIter_mod_eq`), `T^K (2^K * a + b) = T^K b + 3^(odd steps of b) * a`. Both values for
  every `b < 2^K` are packed into one table `buildTable K`, built and checked in the kernel by
  `tableOK`, so one kernel loop iteration does `K` steps.
* `fastCycleCheck K q r n` runs `q` blocks and then `r` single steps from `n` and checks that the
  orbit is back at `n`. `collatzDisproof_of_fastCycleCheck` turns `= true` into
  `CollatzDisproof`.

* One long `decide +kernel` runs out of memory, because the kernel keeps every intermediate value.
  Long cycles are split into segments, each its own declaration checked with
  `terrasIter_of_fastOrbitCheck_eq`, glued with `terrasIter_trans_eq` and closed with
  `collatzDisproof_of_terrasCycle`.

Measured (CPU time, one core) on the orbit of `2^10000 - 1` to `1`, which has `134404` Collatz
steps: forced single Terras steps `4.5 s`, blocks with `K = 8` `0.9 s`, with `K = 12` `4.6 s`, most
of it building and checking the `4096`-entry table. `search/cycle_hunter.py` (`emit_lean_cert`)
writes certificates in this form, with `K = 8` and segments of `20000` blocks.
-/

@[expose] public section

namespace SolveCollatz.Disprove

/-! ### 1. A cycle through `n > 4` avoids `1` -/

/-- If `collatzIter L n = n` and `4 < n`, then no iterate before step `L` equals `1`. -/
theorem collatzIter_ne_one_of_cycle {n L : Nat} (hn : 4 < n) (hcyc : collatzIter L n = n) :
    ∀ j : Nat, j < L → collatzIter j n ≠ 1 := by
  intro j hj h1
  have h : collatzIter (L - j) (collatzIter j n) ≤ 4 := h1 ▸ collatzIter_one_le_four (L - j)
  rw [collatzIter_add, Nat.add_sub_of_le (Nat.le_of_lt hj), hcyc] at h
  omega

/-! ### 2. Forced single-step loops -/

/-- `0` is a fixed point of `terrasIter`. -/
theorem terrasIter_zero_right (r : Nat) : terrasIter r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

/-- `r` Terras steps from `c`. Testing `c` against `0` each round makes the kernel evaluate the
current value, so no chain of unevaluated steps builds up. -/
def runSteps : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun c => c)
    (fun _ ih c => cond (Nat.beq c 0) 0 (ih (terrasStepFast c)))

/-- `runSteps` computes `terrasIter`. -/
theorem runSteps_eq (r c : Nat) : runSteps r c = terrasIter r c := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    show cond (Nat.beq c 0) 0 (runSteps r (terrasStepFast c)) = terrasIter r (terrasStep c)
    by_cases hc : c = 0
    · subst hc
      exact (terrasIter_zero_right r).symm
    · have hb : Nat.beq c 0 = false := by
        cases h : Nat.beq c 0
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hc
      rw [hb, Bool.cond_false, ih, terrasStepFast_eq]

/-- `oddPow K c m = m * 3^j`, where `j` is the number of odd values among the first `K` Terras
iterates of `c`. -/
def oddPow : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ m => m)
    (fun _ ih c m => ih (terrasStepFast c) (cond (Nat.beq (Nat.mod c 2) 0) m (Nat.mul 3 m)))

/-- `oddPow` multiplies by `3 ^ countOnes (terrasParityVec K c)`. -/
theorem oddPow_eq (K c m : Nat) : oddPow K c m = m * 3 ^ countOnes (terrasParityVec K c) := by
  induction K generalizing c m with
  | zero =>
    show m = _
    simp [terrasParityVec, countOnes]
  | succ K ih =>
    show oddPow K (terrasStepFast c) (cond (Nat.beq (Nat.mod c 2) 0) m (Nat.mul 3 m)) = _
    rw [ih, terrasStepFast_eq]
    simp only [terrasParityVec, countOnes]
    by_cases hc : c % 2 = 0
    · have hb : Nat.beq (Nat.mod c 2) 0 = true := Nat.beq_eq.mpr hc
      have hb' : (c % 2 == 1) = false := by simp [hc]
      rw [hb, Bool.cond_true, hb']
      simp
    · have hb : Nat.beq (Nat.mod c 2) 0 = false := by
        cases h : Nat.beq (Nat.mod c 2) 0
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hc
      have hb' : (c % 2 == 1) = true := by simp; omega
      rw [hb, Bool.cond_false, hb']
      simp only [ite_true, Nat.pow_add, Nat.pow_one]
      show 3 * m * 3 ^ countOnes (terrasParityVec K (terrasStep c)) = _
      rw [Nat.mul_comm 3 m, Nat.mul_assoc, Nat.mul_comm 3]

/-! ### 3. The block table -/

/-- Table entry for `b`: `T^K b` in the low `2K` bits, `3^(odd steps)` in the next `2K`. -/
def tableEntry (K b : Nat) : Nat :=
  Nat.add (runSteps K b) (Nat.shiftLeft (oddPow K b 1) (Nat.mul 2 K))

/-- All `2^K` entries, entry `b` at bit offset `4K * b`. -/
def buildTable (K : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i acc => Nat.add acc (Nat.shiftLeft (tableEntry K i) (Nat.mul (Nat.mul 4 K) i)))
    (Nat.pow 2 K)

/-- The `T^K b` field of entry `b` of table `P`. -/
def lookupF (K P b : Nat) : Nat :=
  Nat.land (Nat.shiftRight P (Nat.mul (Nat.mul 4 K) b)) (Nat.sub (Nat.pow 2 (Nat.mul 2 K)) 1)

/-- The `3^(odd steps)` field of entry `b` of table `P`. -/
def lookupM (K P b : Nat) : Nat :=
  Nat.land (Nat.shiftRight P (Nat.add (Nat.mul (Nat.mul 4 K) b) (Nat.mul 2 K)))
    (Nat.sub (Nat.pow 2 (Nat.mul 2 K)) 1)

/-- Check entries `0, …, i - 1` of `P` against `runSteps` and `oddPow`. -/
def tableOKUpTo (K P : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i acc => and (and (Nat.beq (lookupF K P i) (runSteps K i))
      (Nat.beq (lookupM K P i) (oddPow K i 1))) acc)

/-- Check all `2^K` entries of `P`. Any `P` that passes is a correct table, whatever built it. -/
def tableOK (K P : Nat) : Bool :=
  tableOKUpTo K P (Nat.pow 2 K)

/-- Soundness of `tableOKUpTo`. -/
theorem tableOKUpTo_sound (K P : Nat) :
    ∀ i : Nat, tableOKUpTo K P i = true → ∀ b : Nat, b < i →
      lookupF K P b = terrasIter K b ∧
        lookupM K P b = 3 ^ countOnes (terrasParityVec K b) := by
  intro i
  induction i with
  | zero => intro _ b hb; exact absurd hb (Nat.not_lt_zero b)
  | succ i ih =>
    intro h b hb
    have h' : (Nat.beq (lookupF K P i) (runSteps K i) && Nat.beq (lookupM K P i) (oddPow K i 1)
        && tableOKUpTo K P i) = true := h
    simp only [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | heq
    · exact ih h'.2 b hlt
    · subst heq
      rw [Nat.beq_eq, runSteps_eq] at h'
      rw [Nat.beq_eq, oddPow_eq, Nat.one_mul] at h'
      exact ⟨h'.1.1, h'.1.2⟩

/-! ### 4. Block steps -/

/-- `K` Terras steps from `c` in one table lookup: `b = c % 2^K`, `a = c / 2^K`. -/
def blockStep (K P c : Nat) : Nat :=
  Nat.add (lookupF K P (Nat.land c (Nat.sub (Nat.pow 2 K) 1)))
    (Nat.mul (lookupM K P (Nat.land c (Nat.sub (Nat.pow 2 K) 1))) (Nat.shiftRight c K))

/-- With a checked table, `blockStep` is `K` Terras steps. -/
theorem blockStep_eq {K P : Nat} (hP : tableOK K P = true) (c : Nat) :
    blockStep K P c = terrasIter K c := by
  have hb : Nat.land c (Nat.sub (Nat.pow 2 K) 1) = c % 2 ^ K :=
    Nat.and_two_pow_sub_one_eq_mod c K
  have ha : Nat.shiftRight c K = c / 2 ^ K := Nat.shiftRight_eq_div_pow c K
  have ht := tableOKUpTo_sound K P (2 ^ K) hP (c % 2 ^ K) (Nat.mod_lt c (Nat.two_pow_pos K))
  show Nat.add (lookupF K P (Nat.land c (Nat.sub (Nat.pow 2 K) 1)))
    (Nat.mul (lookupM K P (Nat.land c (Nat.sub (Nat.pow 2 K) 1))) (Nat.shiftRight c K)) = _
  rw [hb, ha, ht.1, ht.2, terrasParityVec_mod_eq]
  exact (terrasIter_mod_eq K c).symm

/-- `q` blocks from `c`, forcing the current value each round as in `runSteps`. -/
def runBlocks (K P : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun c => c)
    (fun _ ih c => cond (Nat.beq c 0) 0 (ih (blockStep K P c)))

/-- With a checked table, `q` blocks are `q * K` Terras steps. -/
theorem runBlocks_eq {K P : Nat} (hP : tableOK K P = true) (q c : Nat) :
    runBlocks K P q c = terrasIter (q * K) c := by
  induction q generalizing c with
  | zero =>
    show c = terrasIter (0 * K) c
    rw [Nat.zero_mul]
    rfl
  | succ q ih =>
    show cond (Nat.beq c 0) 0 (runBlocks K P q (blockStep K P c)) = _
    by_cases hc : c = 0
    · subst hc
      exact (terrasIter_zero_right _).symm
    · have hb : Nat.beq c 0 = false := by
        cases h : Nat.beq c 0
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hc
      rw [hb, Bool.cond_false, ih, blockStep_eq hP, terrasIter_add, Nat.succ_mul, Nat.add_comm K]

/-! ### 5. Orbit and cycle checks -/

/-- Check that `q` blocks of `K` Terras steps and then `r` single steps take `n` to `m`. -/
def fastOrbitCheck (K q r n m : Nat) : Bool :=
  and (tableOK K (buildTable K)) (Nat.beq (runSteps r (runBlocks K (buildTable K) q n)) m)

/-- Soundness of `fastOrbitCheck` for the Terras map. -/
theorem terrasIter_of_fastOrbitCheck {K q r n m : Nat} (h : fastOrbitCheck K q r n m = true) :
    terrasIter (q * K + r) n = m := by
  have h' : (tableOK K (buildTable K) &&
      Nat.beq (runSteps r (runBlocks K (buildTable K) q n)) m) = true := h
  simp only [Bool.and_eq_true] at h'
  rw [Nat.beq_eq, runSteps_eq, runBlocks_eq h'.1, terrasIter_add] at h'
  exact h'.2

/-- Soundness of `fastOrbitCheck` for the Collatz map in `Challenge.lean`: `n` reaches `m` in
`L ≥ q * K + r` steps. -/
theorem collatzIter_of_fastOrbitCheck {K q r n m : Nat} (h : fastOrbitCheck K q r n m = true) :
    ∃ L : Nat, q * K + r ≤ L ∧ collatzIter L n = m :=
  ⟨q * K + r + countOnes (terrasParityVec (q * K + r) n), Nat.le_add_right _ _,
    (collatzIter_eq_terrasIter _ n).trans (terrasIter_of_fastOrbitCheck h)⟩

/-- `fastOrbitCheck` with the step count written as one number `t = q * K + r`. -/
theorem terrasIter_of_fastOrbitCheck_eq {K q r n m t : Nat}
    (h : fastOrbitCheck K q r n m = true) (ht : q * K + r = t) : terrasIter t n = m :=
  ht ▸ terrasIter_of_fastOrbitCheck h

/-- Glue two checked orbit segments: `a` steps `x → y` and `b` steps `y → z` give `c = a + b`
steps `x → z`. Certificates split into segments so that each segment is its own declaration and
its own kernel check; one long `decide` runs out of memory. -/
theorem terrasIter_trans_eq {a b c x y z : Nat} (h1 : terrasIter a x = y)
    (h2 : terrasIter b y = z) (hc : a + b = c) : terrasIter c x = z := by
  rw [← hc, ← terrasIter_add, h1, h2]

/-- A Terras-map cycle through `n > 4` is a non-trivial cycle of the map in `Challenge.lean`. -/
theorem hasNontrivialCycle_of_terrasCycle {n t : Nat} (hn : 4 < n) (ht : 0 < t)
    (h : terrasIter t n = n) : HasNontrivialCycle := by
  have hcyc := (collatzIter_eq_terrasIter t n).trans h
  exact ⟨n, _, by omega, by omega, hcyc, collatzIter_ne_one_of_cycle hn hcyc⟩

/-- **Segmented Track B certificate:** a Terras-map cycle through `n > 4` proves
`CollatzDisproof`. Build `h` from segments with `terrasIter_of_fastOrbitCheck_eq` and
`terrasIter_trans_eq`. -/
theorem collatzDisproof_of_terrasCycle {n t : Nat} (hn : 4 < n) (ht : 0 < t)
    (h : terrasIter t n = n) : CollatzDisproof :=
  collatzDisproof_of_hasNontrivialCycle (hasNontrivialCycle_of_terrasCycle hn ht h)

/-- Cycle check in one piece: `4 < n`, at least one step, and the orbit returns to `n`. -/
def fastCycleCheck (K q r n : Nat) : Bool :=
  and (Nat.blt 4 n) (and (Nat.blt 0 (Nat.add (Nat.mul q K) r)) (fastOrbitCheck K q r n n))

/-- **One-piece Track B certificate:** a passing `fastCycleCheck` proves `CollatzDisproof`. -/
theorem collatzDisproof_of_fastCycleCheck {K q r n : Nat}
    (h : fastCycleCheck K q r n = true) : CollatzDisproof := by
  have h' : (Nat.blt 4 n && (Nat.blt 0 (Nat.add (Nat.mul q K) r) &&
      fastOrbitCheck K q r n n)) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h'
  exact collatzDisproof_of_terrasCycle h'.1 h'.2.1 (terrasIter_of_fastOrbitCheck h'.2.2)

/-- Smoke test: `27` reaches `1` after `8` blocks of `8` and `6` more Terras steps. -/
example : fastOrbitCheck 8 8 6 27 1 = true := by decide +kernel

/-- Smoke test: the orbit of `27` is not a cycle of that length. -/
example : fastCycleCheck 8 8 6 27 = false := by decide +kernel

/-- Smoke test of the segmented form: `27 → 638` in `32` steps, `638 → 1` in `38`. -/
example : terrasIter 70 27 = 1 :=
  terrasIter_trans_eq (y := 638)
    (terrasIter_of_fastOrbitCheck_eq (K := 8) (q := 4) (r := 0) (by decide +kernel) rfl)
    (terrasIter_of_fastOrbitCheck_eq (K := 8) (q := 4) (r := 6) (by decide +kernel) rfl) rfl

end SolveCollatz.Disprove

end
