/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.CycleLengthBounds

/-!
# Cycle certificates from a halving-exponent vector (`DISPROVE-007`, part b)

A cycle of the Syracuse map with `k` odd steps is fixed by its vector `v = [e_1, …, e_k]` of
halving exponents: with `S = paritySum v`, its start is `n = parityOffset v / (2^S - 3^k)`
(`syracuse_cycle_equation`). So a certificate needs no start value and no step count, only `v`.

* `followsVec v n` checks that the Syracuse orbit of `n` halves exactly `e_1, …, e_k` times.
* `vecCycleCheck v` checks `3^k < 2^S`, that `2^S - 3^k` divides `parityOffset v`, that the
  quotient `vecStart v` is above `1`, and that `followsVec v (vecStart v)` holds. It does not check
  that the orbit returns: that follows from the affine formula (`syracuseIter_vecStart`).
* Soundness: `collatzDisproof_of_vecCycleCheck`.
* Completeness: `vecCycleCheck_syracuseValVec` (the vector of any Syracuse cycle above `1`
  passes), and `hasNontrivialCycle_iff_exists_vecCycleCheck`: the frozen `HasNontrivialCycle`
  holds exactly when some vector passes.

Cost: the check does one division and one power of `2` per entry of `v`, about the cost of the
forced single steps in `Collatz.Disprove.FastCert` and slower than its blocks, and `v` is a list
literal with one entry per odd step. A cycle allowed by Barina's range has more than `10^11` steps
(`docs/KERNEL_LIMITS.md`), so this format cannot hold a real cycle. Use it for small vectors
that a search engine wants to test exactly (`emit_lean_cert_vec` in `search/cycle_hunter.py`), and
use the equivalence to state searches as searches over vectors.
-/

@[expose] public section

namespace SolveCollatz.Disprove

/-! ### 1. Exact halving counts as a remainder test -/

/-- If `m` is `2^e` modulo `2^(e+1)`, then `m` is an odd number times `2^e`: its `2`-adic
valuation is `e` and its odd part is `m / 2^e`. -/
theorem valuation2_oddPart_of_mod {m e : Nat} (h : m % 2 ^ (e + 1) = 2 ^ e) :
    valuation2 m = e ∧ oddPart m = m / 2 ^ e := by
  have hdiv := Nat.div_add_mod m (2 ^ (e + 1))
  rw [h] at hdiv
  generalize m / 2 ^ (e + 1) = q at hdiv
  have hodd : (2 * q + 1) % 2 = 1 := by omega
  have hm : m = (2 * q + 1) * 2 ^ e := by
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ]
    exact hdiv.symm
  rw [hm, Nat.mul_div_cancel _ (Nat.two_pow_pos e)]
  exact ⟨valuation2_mul_two_pow hodd e, oddPart_mul_two_pow_eq hodd e⟩

/-- Converse of `valuation2_oddPart_of_mod`: a positive `m` is `2^v` modulo `2^(v+1)` for
`v = valuation2 m`, and `m / 2^v` is its odd part. -/
theorem mod_two_pow_valuation2 {m : Nat} (hm : 0 < m) :
    m % 2 ^ (valuation2 m + 1) = 2 ^ valuation2 m ∧ m / 2 ^ valuation2 m = oddPart m := by
  have hfac := oddPart_mul_two_pow m
  have hodd := oddPart_odd hm
  have ho : oddPart m = 2 * (oddPart m / 2) + 1 := by omega
  generalize oddPart m / 2 = c at ho
  generalize valuation2 m = v at hfac
  refine ⟨?_, ?_⟩
  · have hsplit : m = 2 ^ v + 2 ^ (v + 1) * c := by
      rw [← hfac, ho, Nat.mul_comm, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ,
        Nat.add_comm]
    rw [hsplit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_succ (by decide))
  · have hcancel := Nat.mul_div_cancel (oddPart m) (Nat.two_pow_pos v)
    rwa [hfac] at hcancel

/-! ### 2. Following a vector -/

/-- `followsVec v n`: starting from `n`, each `3 * n + 1` is divisible by `2^e` exactly `e` times
for the next entry `e` of `v`. Oddness of `n` is not checked. -/
def followsVec : List Nat → Nat → Bool
  | [], _ => true
  | e :: es, n =>
    and (Nat.beq (Nat.mod (3 * n + 1) (Nat.pow 2 (e + 1))) (Nat.pow 2 e))
      (followsVec es (Nat.div (3 * n + 1) (Nat.pow 2 e)))

/-- Soundness of `followsVec`: the halving exponents of the Syracuse orbit of `n` are `v`. -/
theorem syracuseValVec_of_followsVec {v : List Nat} {n : Nat} (h : followsVec v n = true) :
    syracuseValVec v.length n = v := by
  induction v generalizing n with
  | nil => rfl
  | cons e es ih =>
    have h' : (Nat.beq ((3 * n + 1) % 2 ^ (e + 1)) (2 ^ e) &&
        followsVec es ((3 * n + 1) / 2 ^ e)) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    have hv := valuation2_oddPart_of_mod h'.1
    show syracuseVal n :: syracuseValVec es.length (syracuseStep n) = e :: es
    have hval : syracuseVal n = e := hv.1
    have hstep : syracuseStep n = (3 * n + 1) / 2 ^ e := hv.2
    rw [hval, hstep, ih h'.2]

/-- Completeness of `followsVec`: every orbit follows its own vector of halving exponents. -/
theorem followsVec_syracuseValVec (k n : Nat) : followsVec (syracuseValVec k n) n = true := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hv := mod_two_pow_valuation2 (Nat.succ_pos (3 * n))
    show (Nat.beq ((3 * n + 1) % 2 ^ (syracuseVal n + 1)) (2 ^ syracuseVal n) &&
      followsVec (syracuseValVec k (syracuseStep n)) ((3 * n + 1) / 2 ^ syracuseVal n)) = true
    have hstep : (3 * n + 1) / 2 ^ syracuseVal n = syracuseStep n := hv.2
    rw [hstep, ih, Bool.and_true, Nat.beq_eq]
    exact hv.1

/-! ### 3. The cycle check -/

/-- The only possible start of a cycle with vector `v`: `parityOffset v / (2^S - 3^k)`. -/
def vecStart (v : List Nat) : Nat :=
  Nat.div (parityOffset v) (Nat.sub (Nat.pow 2 (paritySum v)) (Nat.pow 3 v.length))

/-- Check that `v` is the halving-exponent vector of a Syracuse cycle above `1`: `3^k < 2^S`,
`2^S - 3^k` divides `parityOffset v`, the quotient is above `1`, and its orbit follows `v`. -/
def vecCycleCheck (v : List Nat) : Bool :=
  and (Nat.blt (Nat.pow 3 v.length) (Nat.pow 2 (paritySum v)))
    (and (Nat.beq (Nat.mod (parityOffset v)
        (Nat.sub (Nat.pow 2 (paritySum v)) (Nat.pow 3 v.length))) 0)
      (and (Nat.blt 1 (vecStart v)) (followsVec v (vecStart v))))

/-- The four facts a passing `vecCycleCheck` records. -/
theorem vecCycleCheck_iff (v : List Nat) :
    vecCycleCheck v = true ↔ 3 ^ v.length < 2 ^ paritySum v ∧
      parityOffset v % (2 ^ paritySum v - 3 ^ v.length) = 0 ∧ 1 < vecStart v ∧
      followsVec v (vecStart v) = true := by
  show (Nat.blt (3 ^ v.length) (2 ^ paritySum v) &&
    (Nat.beq (parityOffset v % (2 ^ paritySum v - 3 ^ v.length)) 0 &&
      (Nat.blt 1 (vecStart v) && followsVec v (vecStart v)))) = true ↔ _
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]

/-- A passing vector is not empty. -/
theorem length_pos_of_vecCycleCheck {v : List Nat} (h : vecCycleCheck v = true) :
    0 < v.length := by
  have hlt := ((vecCycleCheck_iff v).mp h).1
  cases v with
  | nil => exact absurd hlt (by decide)
  | cons e es => exact Nat.succ_pos _

/-- The orbit returns: after `k` Syracuse steps `vecStart v` is back at itself. The check does
not test this; it follows from `2^S * T^k n = 3^k * n + parityOffset v`. -/
theorem syracuseIter_vecStart {v : List Nat} (h : vecCycleCheck v = true) :
    syracuseIter v.length (vecStart v) = vecStart v := by
  rcases (vecCycleCheck_iff v).mp h with ⟨hlt, hmod, _, hfol⟩
  have hD : (2 ^ paritySum v - 3 ^ v.length) * vecStart v = parityOffset v :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have haff := syracuse_affine_vec_eq v.length (vecStart v)
  rw [syracuseValVec_of_followsVec hfol, ← hD, Nat.sub_mul,
    Nat.add_sub_cancel' (Nat.mul_le_mul_right _ (Nat.le_of_lt hlt))] at haff
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) haff

/-- A Syracuse cycle through `n ≠ 1` never visits `1`, since `1` is a fixed point. -/
theorem syracuseIter_ne_one_of_cycle {k n : Nat} (hn : n ≠ 1) (hcyc : syracuseIter k n = n) :
    ∀ i : Nat, i < k → syracuseIter i n ≠ 1 := by
  intro i hi h1
  have h := syracuseIter_add i (k - i) n
  rw [h1, syracuseIter_one, Nat.add_sub_of_le (Nat.le_of_lt hi), hcyc] at h
  exact hn h.symm

/-- A passing vector gives a non-trivial cycle of the map in `Challenge.lean`. -/
theorem hasNontrivialCycle_of_vecCycleCheck {v : List Nat} (h : vecCycleCheck v = true) :
    HasNontrivialCycle := by
  have hone : 1 < vecStart v := ((vecCycleCheck_iff v).mp h).2.2.1
  exact hasNontrivialCycle_of_syracuse_cycle (length_pos_of_vecCycleCheck h)
    (syracuseIter_vecStart h)
    (syracuseIter_ne_one_of_cycle (Nat.ne_of_gt hone) (syracuseIter_vecStart h))

/-- **Vector Track B certificate (soundness):** a passing `vecCycleCheck` proves
`CollatzDisproof`. -/
theorem collatzDisproof_of_vecCycleCheck {v : List Nat} (h : vecCycleCheck v = true) :
    CollatzDisproof :=
  collatzDisproof_of_hasNontrivialCycle (hasNontrivialCycle_of_vecCycleCheck h)

/-! ### 4. Completeness -/

/-- The vector of a Syracuse cycle through `n` has `vecStart` equal to `n`. -/
theorem vecStart_syracuseValVec {k n : Nat} (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    vecStart (syracuseValVec k n) = n := by
  have hlt := syracuse_cycle_pow_lt hk hcyc
  have heq := syracuse_cycle_equation hcyc
  show parityOffset (syracuseValVec k n) /
    (2 ^ paritySum (syracuseValVec k n) - 3 ^ (syracuseValVec k n).length) = n
  rw [parityOffset_syracuseValVec, paritySum_syracuseValVec, syracuseValVec_length, ← heq]
  exact Nat.mul_div_cancel_left n (Nat.sub_pos_of_lt hlt)

/-- **Completeness:** the halving-exponent vector of every Syracuse cycle through `n > 1`
passes `vecCycleCheck`. -/
theorem vecCycleCheck_syracuseValVec {k n : Nat} (hk : 0 < k) (hn : 1 < n)
    (hcyc : syracuseIter k n = n) : vecCycleCheck (syracuseValVec k n) = true := by
  have hstart := vecStart_syracuseValVec hk hcyc
  have hlt := syracuse_cycle_pow_lt hk hcyc
  have heq := syracuse_cycle_equation hcyc
  refine (vecCycleCheck_iff _).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [paritySum_syracuseValVec, syracuseValVec_length]
    exact hlt
  · rw [parityOffset_syracuseValVec, paritySum_syracuseValVec, syracuseValVec_length, ← heq]
    exact Nat.mul_mod_right _ _
  · rw [hstart]
    exact hn
  · rw [hstart]
    exact followsVec_syracuseValVec k n

/-- **The frozen cycle statement as a search over vectors:** a non-trivial Collatz cycle exists
exactly when some list of halving exponents passes `vecCycleCheck`. -/
theorem hasNontrivialCycle_iff_exists_vecCycleCheck :
    HasNontrivialCycle ↔ ∃ v : List Nat, vecCycleCheck v = true := by
  constructor
  · rintro ⟨n, L, hn, hL, hcyc, hne⟩
    rcases exists_syracuseCycle_of_collatz_cycle hn hL hcyc hne with ⟨C, _⟩
    exact ⟨syracuseValVec C.k C.n_min, vecCycleCheck_syracuseValVec C.k_pos C.one_lt C.cycle⟩
  · rintro ⟨v, hv⟩
    exact hasNontrivialCycle_of_vecCycleCheck hv

/-! ### 5. Smoke tests -/

/-- The trivial cycle `1 → 1` has vector `[2]` and start `1`, so it is rejected. -/
example : vecStart [2] = 1 ∧ vecCycleCheck [2] = false := by decide +kernel

/-- `[1, 2]` gives `2^3 - 3^2 < 0`: rejected at the first test. -/
example : vecCycleCheck [1, 2] = false := by decide +kernel

/-- `[1, 1, 5]` has `2^7 - 3^3 = 101` and offset `23`: rejected, `101` does not divide `23`. -/
example : vecCycleCheck [1, 1, 5] = false := by decide +kernel

/-- The orbit `27 → 41 → 31 → 47 → 71 → 107 → 161 → 121` halves `1, 2, 1, 1, 1, 1, 2` times. -/
example : followsVec [1, 2, 1, 1, 1, 1, 2] 27 = true := by decide +kernel

/-- A wrong exponent is caught: `3 * 27 + 1 = 82` is not divisible by `4`. -/
example : followsVec [2] 27 = false := by decide +kernel

end SolveCollatz.Disprove

end
