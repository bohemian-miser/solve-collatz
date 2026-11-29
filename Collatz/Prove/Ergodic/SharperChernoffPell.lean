/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.CycleLengthBounds
public import Collatz.Prove.Ergodic.SharperChernoff

/-!
# Power-saving exponent `3039/3199` from a closer Pell pair (`DENS-002`)

`sharper_powerSaving_general` turns a pair `(a, b)` with `3 a^2 ≤ b^2` and an exponent `p/q`
into `HasPowerSavingDensityOne HasFiniteStoppingTime p q` once
`4^(q-p) * ((a+b)^2)^q < (8 a^2)^q`, that is once `2 (1 - p/q) < log2 (8 a^2 / (a+b)^2)`.
The right-hand side increases to `log2 (8 / (1 + √3)^2) ≈ 0.1000314` as `b/a` decreases to
`√3`, so the method stops at `p/q ≈ 0.9499843`.

The `19/20` theorem uses the Pell pair `(780, 1351)`, which allows `p/q` down to `0.9499846`.
Here we use the next-but-one Pell pair `(10864, 18817)` (`3 * 10864^2 + 1 = 18817^2`), which
allows `p/q` down to `0.94998431`, and take `p/q = 3039/3199 ≈ 0.94998437`, the fraction with
the smallest denominator in that window. The powers have about `95,000` bits, so the
inequality is checked by `decide` on `fastPow` and transferred with `fastPow_eq`.

This only improves the fifth decimal place: the single-horizon ceiling
`terras_chernoff_tightness` (`frontier/attempts/TERRAS-EXP.toml`) still rules out anything
much below `0.94996` by this method.
-/

@[expose] public section

namespace SolveCollatz

/-- The exponent inequality for the Pell pair `(10864, 18817)` and `p/q = 3039/3199`:
`4^160 * 880961761^3199 < 944211968^3199`, checked through `fastPow`. -/
theorem pell_10864_18817_ratio :
    4 ^ (3199 - 3039) * ((10864 + 18817) * (10864 + 18817)) ^ 3199 <
      (8 * (10864 * 10864)) ^ 3199 := by
  have h : fastPow 4 160 * fastPow 880961761 3199 < fastPow 944211968 3199 := by decide
  rw [fastPow_eq 4 160 (by decide), fastPow_eq 880961761 3199 (by decide),
    fastPow_eq 944211968 3199 (by decide)] at h
  rw [show 3199 - 3039 = 160 by decide,
    show (10864 + 18817) * (10864 + 18817) = 880961761 by decide,
    show 8 * (10864 * 10864) = 944211968 by decide]
  exact h

/-- **Power-saving exponent `3039/3199 ≈ 0.9499844`:** the number of `n < N` without finite
stopping time satisfies `count^3199 < N^3039` for all large `N`. -/
theorem sharper_power_saving_density_3039_3199 :
    HasPowerSavingDensityOne HasFiniteStoppingTime 3039 3199 :=
  sharper_powerSaving_general (a := 10864) (b := 18817) (by decide) (by decide) (by decide)
    (by decide) pell_10864_18817_ratio

end SolveCollatz

end
