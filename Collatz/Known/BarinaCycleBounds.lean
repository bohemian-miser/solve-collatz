/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.EliahouConvergents

/-!
# Cycle-length bounds from a cited verified range (`RANGE-003`)

Eliahou's argument (`eliahou_cf_elimination`) turns a verified range `n < M` into a lower bound
on the length of a non-trivial cycle, using Farey neighbours `pL / qL < log₂ 3 < pU / qU`.
For the ranges verified off-kernel (`2^60` and beyond by Oliveira e Silva; `2^68`, then `2^71`,
by Barina, see `BARINA-2-71` in `frontier/PRIOR_WORK.toml`) the useful neighbours have `qU` in
the billions, so the facts `3 ^ qU < 2 ^ pU` and `2 ^ pL < 3 ^ qL` cannot be checked by
evaluating the powers.

This file checks them without evaluating any power larger than `2 ^ 50508`:

* `PowRatioGe x y p q a b` says `x ^ p / y ^ q ≥ a / b`. Such bounds multiply and raise to powers
  (`powRatioGe_mul`, `powRatioGe_pow`) and can be loosened to smaller fractions
  (`powRatioGe_weaken`).
* The convergents of `log₂ 3` satisfy `c (i+1) = a (i+1) * c i + c (i-1)`, so bounds on
  `2 ^ p / 3 ^ q` for two consecutive convergents give bounds for the next one
  (`powRatioGe_step`). Starting from direct checks at convergents 9 and 10 and rounding to
  40 decimal digits at each step, `ratio_ge_i` and `ratio_le_i` bound convergents 11 to 22.
* `syracuseCycle_bounds_of_ratios` feeds such bounds into `eliahou_cf_elimination`.

Results, with the range as an explicit hypothesis (it is a cited computation, not proved here):

* range `2^60`: at least `397573379` odd steps and total length at least `1027712276`;
* range `2^68` (so also Barina's `2^71`): at least `72057431991` odd steps, at least
  `114208327604` halvings and total length at least `186265759595`. These match the figures
  usually quoted for this range (`114208327604` steps of the map `(3n+1)/2`, `n/2`).

The digits of the chain are produced by `search/range_cert/ratio_chain.py`.
-/

@[expose] public section

namespace SolveCollatz

/-- `PowRatioGe x y p q a b` states `a * y ^ q ≤ b * x ^ p`, that is `x ^ p / y ^ q ≥ a / b`. -/
def PowRatioGe (x y p q a b : Nat) : Prop := a * y ^ q ≤ b * x ^ p

/-- Ratio lower bounds multiply. -/
theorem powRatioGe_mul {x y p₁ q₁ a₁ b₁ p₂ q₂ a₂ b₂ : Nat}
    (h₁ : PowRatioGe x y p₁ q₁ a₁ b₁) (h₂ : PowRatioGe x y p₂ q₂ a₂ b₂) :
    PowRatioGe x y (p₁ + p₂) (q₁ + q₂) (a₁ * a₂) (b₁ * b₂) := by
  unfold PowRatioGe at *
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm b₁]
  exact Nat.mul_le_mul h₁ h₂

/-- Ratio lower bounds raise to powers. -/
theorem powRatioGe_pow {x y p q a b : Nat} (h : PowRatioGe x y p q a b) :
    ∀ n : Nat, PowRatioGe x y (n * p) (n * q) (a ^ n) (b ^ n)
  | 0 => by unfold PowRatioGe; simp
  | n + 1 => by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.pow_succ, Nat.pow_succ]
    exact powRatioGe_mul (powRatioGe_pow h n) h

/-- A ratio lower bound `a / b` implies any smaller one `a' / b'`. -/
theorem powRatioGe_weaken {x y p q a b a' b' : Nat} (h : PowRatioGe x y p q a b)
    (hb : 0 < b) (hr : a' * b ≤ a * b') : PowRatioGe x y p q a' b' := by
  unfold PowRatioGe at *
  have h₁ : a' * b * y ^ q ≤ a * b' * y ^ q := Nat.mul_le_mul_right _ hr
  have h₂ : b' * (a * y ^ q) ≤ b' * (b * x ^ p) := Nat.mul_le_mul_left _ h
  refine Nat.le_of_mul_le_mul_left ?_ hb
  calc b * (a' * y ^ q) = a' * b * y ^ q := by rw [Nat.mul_comm a' b, Nat.mul_assoc]
    _ ≤ a * b' * y ^ q := h₁
    _ = b' * (a * y ^ q) := by rw [Nat.mul_comm a b', Nat.mul_assoc]
    _ ≤ b' * (b * x ^ p) := h₂
    _ = b * (b' * x ^ p) := Nat.mul_left_comm b' b _

/-- One continued-fraction step: bounds at `(p₀, q₀)` and `(p₁, q₁)` give a bound at
`(n * p₁ + p₀, n * q₁ + q₀)`, rounded to `a₂ / b₂`. -/
theorem powRatioGe_step {x y p₀ q₀ a₀ b₀ p₁ q₁ a₁ b₁ p₂ q₂ a₂ b₂ : Nat}
    (h₀ : PowRatioGe x y p₀ q₀ a₀ b₀) (h₁ : PowRatioGe x y p₁ q₁ a₁ b₁) (n : Nat)
    (hp : p₂ = n * p₁ + p₀) (hq : q₂ = n * q₁ + q₀)
    (hb : 0 < b₁ ^ n * b₀) (hr : a₂ * (b₁ ^ n * b₀) ≤ a₁ ^ n * a₀ * b₂) :
    PowRatioGe x y p₂ q₂ a₂ b₂ := by
  subst hp hq
  exact powRatioGe_weaken (powRatioGe_mul (powRatioGe_pow h₁ n) h₀) hb hr

/-- A ratio lower bound above `1` gives `y ^ q < x ^ p`. -/
theorem pow_lt_of_powRatioGe {x y p q a b : Nat} (h : PowRatioGe x y p q a b) (hy : 0 < y)
    (hba : b < a) : y ^ q < x ^ p := by
  unfold PowRatioGe at h
  have hY : 0 < y ^ q := Nat.pow_pos hy
  have hlt : b * y ^ q < b * x ^ p :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hba hY) h
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- If `2 ^ p / 3 ^ q ≥ a / b > 1` and `Q * a ≤ N * (a - b)`, then
`Q * 2 ^ p ≤ N * (2 ^ p - 3 ^ q)`: the gap hypothesis of `eliahou_cf_elimination`. -/
theorem gap_of_powRatioGe {p q a b Q N : Nat} (h : PowRatioGe 2 3 p q a b) (hba : b < a)
    (hN : Q * a ≤ N * (a - b)) : Q * 2 ^ p ≤ N * (2 ^ p - 3 ^ q) := by
  unfold PowRatioGe at h
  generalize 2 ^ p = X at *
  generalize 3 ^ q = Y at *
  have h₁ : (a - b) * X ≤ a * (X - Y) := by
    rw [Nat.sub_mul, Nat.mul_sub]
    exact Nat.sub_le_sub_left h _
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < a by omega)
  calc a * (Q * X) = Q * a * X := by rw [Nat.mul_comm Q a, Nat.mul_assoc]
    _ ≤ N * (a - b) * X := Nat.mul_le_mul_right X hN
    _ = N * ((a - b) * X) := Nat.mul_assoc _ _ _
    _ ≤ N * (a * (X - Y)) := Nat.mul_le_mul_left N h₁
    _ = a * (N * (X - Y)) := Nat.mul_left_comm N a _

/-- If `3 ^ q / 2 ^ p ≥ a / b ≥ 1 / 2` and `p = s + 1`, then `2 ^ s ≤ 3 ^ q`. -/
theorem two_pow_le_of_powRatioGe {p q a b s : Nat} (h : PowRatioGe 3 2 q p a b) (ha : 0 < a)
    (hab : b ≤ 2 * a) (hp : p = s + 1) : 2 ^ s ≤ 3 ^ q := by
  unfold PowRatioGe at h
  subst hp
  rw [Nat.pow_succ] at h
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * a by omega)
  calc 2 * a * 2 ^ s = a * (2 ^ s * 2) := by
        rw [Nat.mul_comm 2 a, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ s)]
    _ ≤ b * 3 ^ q := h
    _ ≤ 2 * a * 3 ^ q := Nat.mul_le_mul_right _ hab

/-- Eliahou's bound from ratio bounds. Given Farey neighbours `pL / qL < log₂ 3 < pU / qU`,
a lower bound `a / b > 1` on `2 ^ pU / 3 ^ qU` that is large enough for the range `M`, and upper
bounds on `2 ^ pU / 3 ^ qU` and `2 ^ pL / 3 ^ qL` (the second below `1`), every `SyracuseCycle`
with `M ≤ n_min` has at least `qU + qL` odd steps and `pU + pL = s + 1` halvings. -/
theorem syracuseCycle_bounds_of_ratios {M pU qU pL qL a b c e c' e' s : Nat}
    (hMpos : 0 < M) (hqU : 0 < qU) (hdet : pU * qL = pL * qU + 1)
    (hUge : PowRatioGe 2 3 pU qU a b) (hba : b < a)
    (hUle : PowRatioGe 3 2 qU pU c e) (hc : 0 < c)
    (hLle : PowRatioGe 3 2 qL pL c' e') (hLlt : e' < c')
    (hN : qU + qL + qU < 3 * M) (hgap : qU * a ≤ (3 * M - (qU + qL)) * (a - b))
    (hhalf : e * e' ≤ 2 * (c * c')) (hs : pU + pL = s + 1)
    (C : SyracuseCycle) (hM : M ≤ C.n_min) :
    qU + qL ≤ C.k ∧ s + 1 ≤ C.totalVal ∧ qU + qL + (s + 1) ≤ C.collatzLen := by
  have hk := eliahou_cf_elimination M pL qL pU qU hMpos hqU
    (pow_lt_of_powRatioGe hLle (by decide) hLlt) (pow_lt_of_powRatioGe hUge (by decide) hba)
    hdet hN (gap_of_powRatioGe hUge hba hgap) C hM
  have hpow : 2 ^ s ≤ 3 ^ (qU + qL) :=
    two_pow_le_of_powRatioGe (powRatioGe_mul hUle hLle) (Nat.mul_pos hc (by omega)) hhalf
      hs
  exact ⟨hk, totalVal_ge_of_k_ge C _ s hk hpow, collatzLen_ge_of_k_ge C _ s hk hpow⟩

/-! ### Bounds on `2 ^ p / 3 ^ q` at the convergents of `log₂ 3`

Generated by `search/range_cert/ratio_chain.py`; all fractions have denominator `10 ^ 40`. -/

/-- `2 ^ 24727 / 3 ^ 15601` has a lower bound (direct check). -/
theorem ratio_ge_9 : PowRatioGe 2 3 24727 15601
    10000181947538930295336336862292555248972 (10 ^ 40) := by
  unfold PowRatioGe; decide +kernel

/-- `2 ^ 24727 / 3 ^ 15601` has an upper bound (direct check). -/
theorem ratio_le_9 : PowRatioGe 3 2 15601 24727
    (10 ^ 40) 10000181947538930295336336862292555248973 := by
  unfold PowRatioGe; decide +kernel

/-- `2 ^ 50508 / 3 ^ 31867` has a lower bound (direct check). -/
theorem ratio_ge_10 : PowRatioGe 2 3 50508 31867
    9999927350925419212791731369173783540188 (10 ^ 40) := by
  unfold PowRatioGe; decide +kernel

/-- `2 ^ 50508 / 3 ^ 31867` has an upper bound (direct check). -/
theorem ratio_le_10 : PowRatioGe 3 2 31867 50508
    (10 ^ 40) 9999927350925419212791731369173783540189 := by
  unfold PowRatioGe; decide +kernel

/-- `2 ^ 125743 / 3 ^ 79335` has a lower bound, from
convergent 11 = 2 * convergent 10 + convergent 9. -/
theorem ratio_ge_11 : PowRatioGe 2 3 125743 79335
    10000036647273903062544127452355939921737 (10 ^ 40) :=
  powRatioGe_step ratio_ge_9 ratio_ge_10 2 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 125743 / 3 ^ 79335` has an upper bound, from
convergent 11 = 2 * convergent 10 + convergent 9. -/
theorem ratio_le_11 : PowRatioGe 3 2 79335 125743
    (10 ^ 40) 10000036647273903062544127452355939921741 :=
  powRatioGe_step ratio_le_9 ratio_le_10 2 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 176251 / 3 ^ 111202` has a lower bound, from
convergent 12 = 1 * convergent 11 + convergent 10. -/
theorem ratio_ge_12 : PowRatioGe 2 3 176251 111202
    9999963997933083221839246071953813786077 (10 ^ 40) :=
  powRatioGe_step ratio_ge_10 ratio_ge_11 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 176251 / 3 ^ 111202` has an upper bound, from
convergent 12 = 1 * convergent 11 + convergent 10. -/
theorem ratio_le_12 : PowRatioGe 3 2 111202 176251
    (10 ^ 40) 9999963997933083221839246071953813786083 :=
  powRatioGe_step ratio_le_10 ratio_le_11 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 301994 / 3 ^ 190537` has a lower bound, from
convergent 13 = 1 * convergent 12 + convergent 11. -/
theorem ratio_ge_13 : PowRatioGe 2 3 301994 190537
    10000000645075048523645817956179797976586 (10 ^ 40) :=
  powRatioGe_step ratio_ge_11 ratio_ge_12 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 301994 / 3 ^ 190537` has an upper bound, from
convergent 13 = 1 * convergent 12 + convergent 11. -/
theorem ratio_le_13 : PowRatioGe 3 2 190537 301994
    (10 ^ 40) 10000000645075048523645817956179797976597 :=
  powRatioGe_step ratio_le_11 ratio_le_12 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 16785921 / 3 ^ 10590737` has a lower bound, from
convergent 14 = 55 * convergent 13 + convergent 12. -/
theorem ratio_ge_14 : PowRatioGe 2 3 16785921 10590737
    9999999476994813767468820148280181045439 (10 ^ 40) :=
  powRatioGe_step ratio_ge_12 ratio_ge_13 55 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 16785921 / 3 ^ 10590737` has an upper bound, from
convergent 14 = 55 * convergent 13 + convergent 12. -/
theorem ratio_le_14 : PowRatioGe 3 2 10590737 16785921
    (10 ^ 40) 9999999476994813767468820148280181046051 :=
  powRatioGe_step ratio_le_12 ratio_le_13 55 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 17087915 / 3 ^ 10781274` has a lower bound, from
convergent 15 = 1 * convergent 14 + convergent 13. -/
theorem ratio_ge_15 : PowRatioGe 2 3 17087915 10781274
    10000000122069828553355049397613124581751 (10 ^ 40) :=
  powRatioGe_step ratio_ge_13 ratio_ge_14 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 17087915 / 3 ^ 10781274` has an upper bound, from
convergent 15 = 1 * convergent 14 + convergent 13. -/
theorem ratio_le_15 : PowRatioGe 3 2 10781274 17087915
    (10 ^ 40) 10000000122069828553355049397613124582375 :=
  powRatioGe_step ratio_le_13 ratio_le_14 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 85137581 / 3 ^ 53715833` has a lower bound, from
convergent 16 = 4 * convergent 15 + convergent 14. -/
theorem ratio_ge_16 : PowRatioGe 2 3 85137581 53715833
    9999999965274111384253082357125880486150 (10 ^ 40) :=
  powRatioGe_step ratio_ge_14 ratio_ge_15 4 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 85137581 / 3 ^ 53715833` has an upper bound, from
convergent 16 = 4 * convergent 15 + convergent 14. -/
theorem ratio_le_16 : PowRatioGe 3 2 53715833 85137581
    (10 ^ 40) 9999999965274111384253082357125880489259 :=
  powRatioGe_step ratio_le_14 ratio_le_15 4 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 272500658 / 3 ^ 171928773` has a lower bound, from
convergent 17 = 3 * convergent 16 + convergent 15. -/
theorem ratio_ge_17 : PowRatioGe 2 3 272500658 171928773
    10000000017892161796185521606148863599294 (10 ^ 40) :=
  powRatioGe_step ratio_ge_15 ratio_ge_16 3 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 272500658 / 3 ^ 171928773` has an upper bound, from
convergent 17 = 3 * convergent 16 + convergent 15. -/
theorem ratio_le_17 : PowRatioGe 3 2 171928773 272500658
    (10 ^ 40) 10000000017892161796185521606148863609246 :=
  powRatioGe_step ratio_le_15 ratio_le_16 3 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 357638239 / 3 ^ 225644606` has a lower bound, from
convergent 18 = 1 * convergent 17 + convergent 16. -/
theorem ratio_ge_18 : PowRatioGe 2 3 357638239 225644606
    9999999983166273118306482200348671436890 (10 ^ 40) :=
  powRatioGe_step ratio_ge_16 ratio_ge_17 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 357638239 / 3 ^ 225644606` has an upper bound, from
convergent 18 = 1 * convergent 17 + convergent 16. -/
theorem ratio_le_18 : PowRatioGe 3 2 225644606 357638239
    (10 ^ 40) 9999999983166273118306482200348671449952 :=
  powRatioGe_step ratio_le_16 ratio_le_17 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 630138897 / 3 ^ 397573379` has a lower bound, from
convergent 19 = 1 * convergent 18 + convergent 17. -/
theorem ratio_ge_19 : PowRatioGe 2 3 630138897 397573379
    10000000001058434884372827306491735935750 (10 ^ 40) :=
  powRatioGe_step ratio_ge_17 ratio_ge_18 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 630138897 / 3 ^ 397573379` has an upper bound, from
convergent 19 = 1 * convergent 18 + convergent 17. -/
theorem ratio_le_19 : PowRatioGe 3 2 397573379 630138897
    (10 ^ 40) 10000000001058434884372827306491735958765 :=
  powRatioGe_step ratio_le_17 ratio_le_18 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 9809721694 / 3 ^ 6189245291` has a lower bound, from
convergent 20 = 15 * convergent 19 + convergent 18. -/
theorem ratio_ge_20 : PowRatioGe 2 3 9809721694 6189245291
    9999999999042796368935772381736687838044 (10 ^ 40) :=
  powRatioGe_step ratio_ge_18 ratio_ge_19 15 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 9809721694 / 3 ^ 6189245291` has an upper bound, from
convergent 20 = 15 * convergent 19 + convergent 18. -/
theorem ratio_le_20 : PowRatioGe 3 2 6189245291 9809721694
    (10 ^ 40) 9999999999042796368935772381736688196332 :=
  powRatioGe_step ratio_le_18 ratio_le_19 15 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 10439860591 / 3 ^ 6586818670` has a lower bound, from
convergent 21 = 1 * convergent 20 + convergent 19. -/
theorem ratio_ge_21 : PowRatioGe 2 3 10439860591 6586818670
    10000000000101231253207285916771752153072 (10 ^ 40) :=
  powRatioGe_step ratio_ge_19 ratio_ge_20 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 10439860591 / 3 ^ 6586818670` has an upper bound, from
convergent 21 = 1 * convergent 20 + convergent 19. -/
theorem ratio_le_21 : PowRatioGe 3 2 6586818670 10439860591
    (10 ^ 40) 10000000000101231253207285916771752534376 :=
  powRatioGe_step ratio_le_19 ratio_le_20 1 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 103768467013 / 3 ^ 65470613321` has a lower bound, from
convergent 22 = 9 * convergent 21 + convergent 20. -/
theorem ratio_ge_22 : PowRatioGe 2 3 103768467013 65470613321
    9999999999953877647751028561700624116107 (10 ^ 40) :=
  powRatioGe_step ratio_ge_20 ratio_ge_21 9 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- `2 ^ 103768467013 / 3 ^ 65470613321` has an upper bound, from
convergent 22 = 9 * convergent 21 + convergent 20. -/
theorem ratio_le_22 : PowRatioGe 3 2 65470613321 103768467013
    (10 ^ 40) 9999999999953877647751028561700627906132 :=
  powRatioGe_step ratio_le_20 ratio_le_21 9 (by decide) (by decide) (by decide)
    (by decide +kernel)

/-! ### Instances at the verified ranges `2^60` and `2^68` -/

/-- A `SyracuseCycle` with `2 ^ 60 ≤ n_min` has at least `397573379` odd steps, at least
`630138897` halvings and total length at least `1027712276`
(neighbours `357638239 / 225644606 < log₂ 3 < 272500658 / 171928773`). -/
theorem syracuseCycle_bounds_of_two_pow_60 (C : SyracuseCycle) (hM : 2 ^ 60 ≤ C.n_min) :
    397573379 ≤ C.k ∧ 630138897 ≤ C.totalVal ∧ 1027712276 ≤ C.collatzLen :=
  syracuseCycle_bounds_of_ratios (M := 2 ^ 60) (s := 630138896) (by decide) (by decide)
    (by decide) ratio_ge_17 (by decide) ratio_le_17 (by decide) ratio_le_18 (by decide)
    (by decide) (by decide) (by decide) (by decide) C hM

/-- A `SyracuseCycle` with `2 ^ 68 ≤ n_min` has at least `72057431991` odd steps, at least
`114208327604` halvings and total length at least `186265759595`
(neighbours `103768467013 / 65470613321 < log₂ 3 < 10439860591 / 6586818670`). -/
theorem syracuseCycle_bounds_of_two_pow_68 (C : SyracuseCycle) (hM : 2 ^ 68 ≤ C.n_min) :
    72057431991 ≤ C.k ∧ 114208327604 ≤ C.totalVal ∧ 186265759595 ≤ C.collatzLen :=
  syracuseCycle_bounds_of_ratios (M := 2 ^ 68) (s := 114208327603) (by decide) (by decide)
    (by decide) ratio_ge_21 (by decide) ratio_le_21 (by decide) ratio_le_22 (by decide)
    (by decide) (by decide) (by decide) (by decide) C hM

/-- If every `2 ≤ m < 2 ^ 60` has finite stopping time (verified off-kernel, cited, not proved
here), every non-trivial Collatz cycle has length at least `1027712276`. -/
theorem collatzCycle_length_ge_of_range_two_pow_60
    (hstop : ∀ m : Nat, 2 ≤ m → m < 2 ^ 60 → HasFiniteStoppingTime m)
    {n L : Nat} (hn : 0 < n) (hL : 0 < L)
    (hcyc : collatzIter L n = n) (hne : ∀ j : Nat, j < L → collatzIter j n ≠ 1) :
    1027712276 ≤ L := by
  rcases exists_syracuseCycle_of_collatz_cycle hn hL hcyc hne with ⟨C, hlen⟩
  have h := (syracuseCycle_bounds_of_two_pow_60 C
    (syracuseCycle_min_ge_of_stopping _ (fun m h₁ h₂ => hstop m h₁ h₂) C)).2.2
  omega

/-- If every `2 ≤ m < 2 ^ 68` has finite stopping time (verified off-kernel by Barina, cited,
not proved here),
every non-trivial Collatz cycle has length at least `186265759595`. -/
theorem collatzCycle_length_ge_of_range_two_pow_68
    (hstop : ∀ m : Nat, 2 ≤ m → m < 2 ^ 68 → HasFiniteStoppingTime m)
    {n L : Nat} (hn : 0 < n) (hL : 0 < L)
    (hcyc : collatzIter L n = n) (hne : ∀ j : Nat, j < L → collatzIter j n ≠ 1) :
    186265759595 ≤ L := by
  rcases exists_syracuseCycle_of_collatz_cycle hn hL hcyc hne with ⟨C, hlen⟩
  have h := (syracuseCycle_bounds_of_two_pow_68 C
    (syracuseCycle_min_ge_of_stopping _ (fun m h₁ h₂ => hstop m h₁ h₂) C)).2.2
  omega

/-- With Barina's range `2 ^ 71` as a named hypothesis (`BARINA-2-71`, cited, not proved here),
every non-trivial Collatz cycle has length at least `186265759595`. -/
theorem collatzCycle_length_ge_of_barina
    (hBarina : ∀ m : Nat, 2 ≤ m → m < 2 ^ 71 → HasFiniteStoppingTime m)
    {n L : Nat} (hn : 0 < n) (hL : 0 < L)
    (hcyc : collatzIter L n = n) (hne : ∀ j : Nat, j < L → collatzIter j n ≠ 1) :
    186265759595 ≤ L :=
  collatzCycle_length_ge_of_range_two_pow_68
    (fun m h₁ h₂ => hBarina m h₁ (Nat.lt_of_lt_of_le h₂ (by decide))) hn hL hcyc hne

end SolveCollatz
