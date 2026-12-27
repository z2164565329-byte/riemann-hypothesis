/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Trapezoid
import all PrimeWindow

/-!
# Detecting excesses and deficits of primes

The same mixed Riesz difference detects both an excess of von Mangoldt
mass on the plateau of a trapezoid and a deficit on its whole support.
Retaining the decay of the gamma contribution allows the relative width
to shrink all the way to the reciprocal of the starting point.
-/

public section

namespace TauCeti

open Real LFunctions PrimitiveDirichletCharacter
open scoped Chebyshev ArithmeticFunction.vonMangoldt

open Complex in
private theorem gamma_decay {z r s : ℝ} (hz : 3 ≤ z) (hr : 1 ≤ r)
    (hr' : r ≤ 2) (hs : 1 ≤ s) :
    ‖mixedRiesz (rieszGammaCorrection 2 2) z r s‖ ≤ 6 / z ^ 2 := by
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
    _ = _ := by ring

private theorem mixed_remainder_le {z r s : ℝ} (hz : 3 ≤ z) (hr : 1 ≤ r)
    (hr' : r ≤ 2) (hs : 1 ≤ s) :
    let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
    ‖mixedRiesz R z r s‖ ≤
      ‖mixedRiesz (rieszZeroSeries zetaEntireCompletion) z r s‖ + 6 / z ^ 2 := by
  intro R
  have hz' : 1 ≤ z := by linarith
  have hzr := one_le_mul_of_one_le_of_one_le hz' hr
  have hzs := one_le_mul_of_one_le_of_one_le hz' hs
  let Z := rieszZeroSeries zetaEntireCompletion
  let G := rieszGammaCorrection 2 2
  have he : mixedRiesz R z r s = mixedRiesz Z z r s + mixedRiesz G z r s := by
    unfold mixedRiesz R Z G
    rw [rieszRemainder_one_eq_riemannZetaRieszZeroSide (one_le_mul_of_one_le_of_one_le hzs hr),
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hzs,
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hzr,
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hz']
    simp only [riemannZetaRieszZeroSide_def]
    ring
  rw [he]
  exact (norm_add_le ..).trans (add_le_add le_rfl (gamma_decay hz hr hr' hs))

private theorem gamma_small {z d : ℝ} (hz : 12 ≤ z) (hd : 1 ≤ d * z) :
    6 / z ^ 2 ≤ d ^ 2 * z / 2 := by
  have hp : 0 < z := by linarith
  have he := one_le_pow₀ hd (n := 2)
  rw [mul_pow] at he
  field_simp
  linarith only [hz, mul_le_mul_of_nonneg_right he hp.le]

/-- The real part of the mixed difference is approximated by its main term
up to the absolute value of the zero sum and a rapidly decreasing error. -/
theorem mixed_psi_bounds {z r s : ℝ} (hz : 3 ≤ z) (hr : 1 ≤ r)
    (hr' : r ≤ 2) (hs : 1 ≤ s) :
    let E := ‖mixedRiesz (rieszZeroSeries zetaEntireCompletion) z r s‖ + 6 / z ^ 2
    (r - 1) * (ψ (z * s) - ψ (z * r)) ≤ z * r * (s - 1) * (r - 1) + E ∧
      z * (s - 1) * (r - 1) ≤ (r - 1) * (ψ (z * s * r) - ψ z) + E := by
  intro E
  let S := rieszSum (fun n ↦ (Λ n : ℂ))
  let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
  have hz₀ : 0 < z := by linarith
  have hr₀ := zero_lt_one.trans_le hr
  have hs₀ : 0 < s := by linarith
  have he : mixedRiesz S z r s =
      ((z * r * (s - 1) * log r : ℝ) : ℂ) + mixedRiesz R z r s := by
    unfold mixedRiesz S R
    rw [rieszRemainder_one, rieszRemainder_one, rieszRemainder_one, rieszRemainder_one,
      log_mul (mul_pos hz₀ hs₀).ne' hr₀.ne', log_mul hz₀.ne' hs₀.ne', log_mul hz₀.ne' hr₀.ne']
    push_cast
    ring
  have h₁ : (r - 1) * (ψ (z * s) - ψ (z * r)) ≤ (mixedRiesz S z r s).re :=
    psi_sub_le_mixedRiesz_re hz₀.le hr hs
  have h₂ : (mixedRiesz S z r s).re ≤ (r - 1) * (ψ (z * s * r) - ψ z) := by
    rw [mixedRiesz, Complex.sub_re, mul_sub]
    exact sub_le_sub (rieszSum_dilate_mem_Icc (mul_pos hz₀ hs₀).le hr).2
      (rieszSum_dilate_mem_Icc hz₀.le hr).1
  have hb : |(mixedRiesz R z r s).re| ≤ E :=
    (Complex.abs_re_le_norm _).trans (mixed_remainder_le hz hr hr' hs)
  rw [he, Complex.add_re, Complex.ofReal_re] at h₁ h₂
  have ha := sub_nonneg.mpr hs
  constructor
  · exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr₀)
      (mul_nonneg (mul_pos hz₀ hr₀).le ha)) (abs_le.mp hb).2)
  · have ht := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log hr₀.le)
      (mul_nonneg hz₀.le ha)
    linarith only [ht, h₂, (abs_le.mp hb).1]

/-- A large mass on the plateau or a small mass on the full support
forces a large value of the mixed difference over the zeros. -/
theorem large_mixed_of_psi {z d : ℝ} (hz : 12 ≤ z) (hd : 0 < d) (hd' : d ≤ 1 / 16)
    (hdz : 1 ≤ d * z)
    (ha : 19 / 2 * d * z ≤ ψ (z * (1 + 8 * d)) - ψ (z * (1 + d)) ∨
      ψ (z * (1 + 8 * d) * (1 + d)) - ψ z ≤ 7 * d * z) :
    d ^ 2 * z / 2 ≤
      ‖mixedRiesz (rieszZeroSeries zetaEntireCompletion) z (1 + d) (1 + 8 * d)‖ := by
  obtain ⟨h₁, h₂⟩ := mixed_psi_bounds (z := z) (r := 1 + d) (s := 1 + 8 * d)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [add_sub_cancel_left] at h₁ h₂
  have hp : 0 < z := by linarith
  have hg := gamma_small hz hdz
  rcases ha with ha | ha
  · linarith only [hg, h₁, mul_le_mul_of_nonneg_left ha hd.le,
      mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ d ^ 2 * z)]
  · linarith only [hg, h₂, mul_le_mul_of_nonneg_left ha hd.le]

end TauCeti
