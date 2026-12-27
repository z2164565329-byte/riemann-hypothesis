/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Trapezoid
import all PrimeWindow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# An upper estimate for primes in a short interval

The relative smoothing width is `y / (D x)`. We use a constant `D` close to the
square-root range. A growing `D` saves two logarithms in the main term when
`y` is large. Throughout, the zero sum is estimated without a height cutoff.
-/

public section

open Real
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

open LFunctions PrimitiveDirichletCharacter

/-- Nonnegativity of the prime side suffices even when the ratio exceeds two. -/
private theorem squareWeight_upper {r : ℝ} (hr : 1 ≤ r) :
    let Z := rieszZeroSeries zetaEntireCompletion
    squareWeight Z r ≤
      (r + 1) * log ((r + 1) / 2) + (r - 1) *
        (2 * log r - log (r - 1) - eulerMascheroniConstant - log (2 * π)) := by
  intro Z
  have hs := rieszSum_vonMangoldt_re_nonneg r
  have he := rieszRemainder_one_eq_riemannZetaRieszZeroSide hr
  rw [rieszRemainder_one, riemannZetaRieszZeroSide_def, rieszGammaCorrection_two hr] at he
  have hre := congrArg Complex.re he
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] at hre
  unfold squareWeight Z
  rw [rieszZeroSeries_zetaEntireCompletion_one, Complex.ofReal_re,
    log_div (by linarith) (by norm_num),
    show 4 * π = 2 * (2 * π) by ring, log_mul (by norm_num) (by positivity)]
  linarith only [hre, hs]

/-- The coefficient `1/2` is uniform in both relative increments. -/
private theorem squareWeight_le_half_log {r x : ℝ} (hx : 0 < x) (hr : 1 < r)
    (hr' : r ≤ 4) (hstep : 2 ^ 15 ≤ (r - 1) * √x) :
    squareWeight (rieszZeroSeries zetaEntireCompletion) r ≤ (r - 1) * (log x / 2) := by
  have hd := sub_pos.mpr hr
  have ha := log_le_sub_one_of_pos (by linarith : 0 < (r + 1) / 2)
  have hb := log_le_sub_one_of_pos (by linarith : 0 < r)
  have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 15) hstep
  rw [log_pow, Nat.cast_ofNat, log_mul hd.ne' (by positivity), log_sqrt hx.le] at ht
  have hz : (r + 1) / 2 + 2 * (r - 1) - log (r - 1) -
      eulerMascheroniConstant - log (2 * π) ≤ log x / 2 := by
    linarith [log_two_gt_d9, one_half_lt_eulerMascheroniConstant,
      log_nonneg (show 1 ≤ 2 * π by linarith [pi_gt_three])]
  refine (squareWeight_upper hr.le).trans ?_
  linear_combination (r + 1) * ha + 2 * (r - 1) * hb + (r - 1) * hz

open Complex in
private theorem norm_mixedRiesz_gamma_le {z r s : ℝ} (hz : 3 ≤ z) (hr : 1 ≤ r)
    (hr' : r ≤ 2) (hs : 1 ≤ s) :
    ‖mixedRiesz (rieszGammaCorrection 2 2) z r s‖ ≤ 1 := by
  have hz' : 1 ≤ z := by linarith
  have hz₀ := zero_le_one.trans hz'
  have hzs := le_mul_of_one_le_right hz₀ hs
  have hzr := le_mul_of_one_le_right hz₀ hr
  have hzsr := hzs.trans (le_mul_of_one_le_right (hz₀.trans hzs) hr)
  unfold mixedRiesz
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans ?_)
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
  calc
    _ ≤ 1 / z ^ 2 + 2 * (1 / z ^ 2) + (1 / z ^ 2 + 2 * (1 / z ^ 2)) := by
      exact add_le_add
        (add_le_add (norm_gamma_even_le hz' hzsr)
          (mul_le_mul hr' (norm_gamma_even_le hz' hzs) (norm_nonneg _) (by norm_num)))
        (add_le_add (norm_gamma_even_le hz' hzr)
          (mul_le_mul hr' (norm_gamma_even_le hz' le_rfl) (norm_nonneg _) (by norm_num)))
    _ ≤ _ := by
      have : 0 < z := by linarith
      field_simp
      nlinarith

private theorem norm_mixedRiesz_remainder_le (h : RiemannHypothesis)
    {z r s : ℝ} (hz : 3 ≤ z) (hr : 1 < r) (hr' : r ≤ 2) (hs : r ≤ s) (hs' : s ≤ 4)
    (hstep : 2 ^ 15 ≤ (r - 1) * √(z * r)) :
    let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
    ‖mixedRiesz R z r s‖ ≤
      √(z * r) * (((r - 1) + (s - 1) / 4) * (log (z * r) / 2)) + 1 := by
  intro R
  have hz' : 1 ≤ z := by linarith
  have hzr := one_le_mul_of_one_le_of_one_le hz' hr.le
  have hzs := one_le_mul_of_one_le_of_one_le hz' (hr.le.trans hs)
  let Z := rieszZeroSeries zetaEntireCompletion
  let G := rieszGammaCorrection 2 2
  have he : mixedRiesz R z r s = mixedRiesz Z z r s + mixedRiesz G z r s := by
    unfold mixedRiesz R Z G
    rw [rieszRemainder_one_eq_riemannZetaRieszZeroSide (one_le_mul_of_one_le_of_one_le hzs hr.le),
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hzs,
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hzr,
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hz']
    simp only [riemannZetaRieszZeroSide_def]
    ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ?_
    (norm_mixedRiesz_gamma_le hz hr.le hr' (hr.le.trans hs)))
  refine (norm_mixedRiesz_zeroSeries_le_of_riemannHypothesis h
    (zero_le_one.trans hz') (zero_lt_one.trans hr).le (zero_lt_one.trans (hr.trans_le hs)).le).trans
    (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  have hp := zero_lt_one.trans_le hzr
  have hsstep := hstep.trans (mul_le_mul_of_nonneg_right (show r - 1 ≤ s - 1 by linarith)
    (sqrt_nonneg _))
  have ha := squareWeight_le_half_log hp hr (by linarith) hstep
  have hb := squareWeight_le_half_log hp (hr.trans_le hs) hs' hsstep
  linarith only [ha, hb]

/-- Four evaluations convert the upper trapezoid into a main term and
an error of order `√(zr) log(zr)` times the two relative widths. -/
theorem psi_sub_le_mixed_of_riemannHypothesis (h : RiemannHypothesis)
    {z r s : ℝ} (hz : 3 ≤ z) (hr : 1 < r) (hr' : r ≤ 2) (hs : r ≤ s) (hs' : s ≤ 4)
    (hstep : 2 ^ 15 ≤ (r - 1) * √(z * r)) :
    (r - 1) * (ψ (z * s) - ψ (z * r)) ≤
      z * r * (s - 1) * (r - 1) + √(z * r) * (((r - 1) + (s - 1) / 4) *
        (log (z * r) / 2)) + 1 := by
  let S := rieszSum (fun n ↦ (Λ n : ℂ))
  let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
  have hz₀ : 0 < z := by linarith
  have hr₀ : 0 < r := by linarith
  have hs₀ : 0 < s := by linarith
  have he : mixedRiesz S z r s =
      ((z * r * (s - 1) * log r : ℝ) : ℂ) + mixedRiesz R z r s := by
    unfold mixedRiesz S R
    rw [rieszRemainder_one, rieszRemainder_one, rieszRemainder_one, rieszRemainder_one,
      log_mul (mul_pos hz₀ hs₀).ne' hr₀.ne', log_mul hz₀.ne' hs₀.ne', log_mul hz₀.ne' hr₀.ne']
    push_cast
    ring
  refine (psi_sub_le_mixedRiesz_re hz₀.le hr.le (hr.le.trans hs)).trans ?_
  rw [show mixedRiesz (rieszSum (fun n ↦ (Λ n : ℂ))) z r s = _ from he,
    Complex.add_re, Complex.ofReal_re, add_assoc (z * r * (s - 1) * (r - 1))]
  refine add_le_add (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr₀)
    (mul_nonneg (mul_pos hz₀ hr₀).le (sub_nonneg.mpr (hr.le.trans hs)))) ?_
  exact (Complex.re_le_norm _).trans (norm_mixedRiesz_remainder_le h hz hr hr' hs hs' hstep)

/-- For `6 ≤ x` and `0 < y ≤ x`, smooth over relative width `y/(D x)`.
The condition on the width is independent of the logarithm. -/
theorem psi_sub_le_of_riemannHypothesis (h : RiemannHypothesis)
    {x y D : ℝ} (hx : 6 ≤ x) (hy : 0 < y) (hyx : y ≤ x)
    (hD : 1 ≤ D) (hw : 2 ^ 15 * D * √x ≤ y) :
    ψ (x + y) - ψ x ≤ y + (1 + y / x) / D * y +
      ((5 + D + y / x) / 8 * log x + 1) * √x := by
  have hx₀ : 0 < x := by linarith
  have hd₀ : 0 < D := by linarith
  let t := y / x
  let d := t / D
  let r := 1 + d
  let s := r * (1 + t)
  let z := x / r
  have ht : 0 < t := div_pos hy hx₀
  have ht' : t ≤ 1 := (div_le_one hx₀).mpr hyx
  have hd : 0 < d := div_pos ht hd₀
  have hd' : d ≤ 1 := (div_le_one hd₀).mpr (ht'.trans hD)
  have hr : 1 < r := by unfold r; linarith
  have hr' : r ≤ 2 := by unfold r; linarith
  have hr₀ := zero_lt_one.trans hr
  have hs : r ≤ s := le_mul_of_one_le_right hr₀.le (by linarith : 1 ≤ 1 + t)
  have hs' : s ≤ 4 := by
    unfold s
    nlinarith
  have hz : 3 ≤ z := (le_div_iff₀ hr₀).mpr (by linarith)
  have hzr : z * r = x := div_mul_cancel₀ x hr₀.ne'
  have hzs : z * s = x + y := by
    unfold s
    rw [← mul_assoc, hzr, mul_add, mul_one]
    unfold t
    rw [mul_div_cancel₀ y hx₀.ne']
  have he : d * D = t := div_mul_cancel₀ t hd₀.ne'
  have ht₁ : t * x = y := div_mul_cancel₀ y hx₀.ne'
  have hwidth : 2 ^ 15 ≤ d * √x := by
    apply le_of_mul_le_mul_right _ (mul_pos hd₀ (by positivity : 0 < √x))
    calc
      _ = 2 ^ 15 * D * √x := by ring
      _ ≤ y := hw
      _ = d * √x * (D * √x) := by
        rw [show d * √x * (D * √x) = d * D * (√x) ^ 2 by ring, he, sq_sqrt hx₀.le, ht₁]
  have hr₁ : r - 1 = d := add_sub_cancel_left _ _
  have hs₁ : s - 1 = d * (1 + D + t) := by
    unfold s r
    linear_combination -he
  have h₁ := psi_sub_le_mixed_of_riemannHypothesis h hz hr hr' hs hs'
    (by rw [hzr, hr₁]; exact hwidth)
  rw [hzr, hzs, hr₁, hs₁] at h₁
  have ha : 1 ≤ d * √x := by linarith
  have hb : x * (d * (1 + D + t)) = y + (1 + t) / D * y := by
    rw [← ht₁]
    unfold d
    field_simp
    ring
  rw [hb] at h₁
  apply le_of_mul_le_mul_left _ hd
  change d * (ψ (x + y) - ψ x) ≤ d * (y + (1 + t) / D * y + ((5 + D + t) / 8 * log x + 1) * √x)
  linear_combination h₁ + ha

end TauCeti
