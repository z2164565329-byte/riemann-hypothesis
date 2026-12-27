/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import PoissonBands
public import Trapezoid
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Bridge.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth

/-!
# A finite spectrum for the mixed Riesz difference

On RH the real part of every zero in the sum is one half. Extracting
the square root gives a uniformly approximable sum of pure frequencies
on the whole positive axis. The energy bound is independent of the
choice of truncation and does not assume simple or separated zeros.
-/

public section

namespace TauCeti.LFunctions

open Set Complex MellinMoment
open scoped Real

/-- The exponent after removing the common square root. -/
@[expose] noncomputable def centered (ρ : ℂ) : ℂ := ρ - 1 / 2

/-- The coefficient of the normalized mixed Riesz difference. -/
@[expose] noncomputable def amplitude (r s : ℝ) (ρ : ℂ) : ℂ :=
  (zetaZeroMult ρ : ℂ) / (ρ * (1 - ρ)) * (((r : ℂ) ^ ρ - r) * ((s : ℂ) ^ ρ - 1))

private theorem norm_amplitude_le {r s T : ℝ} (hT : 0 < T) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 2) (ht : T * (s - 1) ≤ 1) {ρ : ℂ} (hρ : ρ.re ≤ 1) :
    ‖amplitude r s ρ‖ ≤ 32 * ((zetaZeroMult ρ : ℝ) / (T + |ρ.im|) ^ 2) := by
  have hr₀ := zero_lt_one.trans_le hr
  have h₁ := norm_cpow_sub_one_div_le_of_mul_sub_le_one (hr.trans hrs) hs hT ht hρ
  have h₂ := norm_cpow_sub_one_div_le_of_mul_sub_le_one (z := ρ - 1) hr (hrs.trans hs) hT
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right hrs 1) hT.le).trans ht)
    (by rw [sub_re, one_re]; linarith)
  rw [sub_im, one_im, sub_zero] at h₂
  have he : (r : ℂ) * ((r : ℂ) ^ (ρ - 1) - 1) = (r : ℂ) ^ ρ - r := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr hr₀.ne'), cpow_one, mul_sub,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr₀.ne'), mul_one]
  have hf : amplitude r s ρ = -(zetaZeroMult ρ : ℂ) * r *
      (((s : ℂ) ^ ρ - 1) / ρ) * (((r : ℂ) ^ (ρ - 1) - 1) / (ρ - 1)) := by
    rw [amplitude, ← he, show 1 - ρ = -(ρ - 1) by ring, mul_neg, div_neg]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hf, norm_mul, norm_mul, norm_mul, norm_neg, norm_natCast, norm_real,
    Real.norm_eq_abs, abs_of_pos hr₀]
  refine le_trans (b := (zetaZeroMult ρ : ℝ) * 2 * (4 / (T + |ρ.im|)) *
    (4 / (T + |ρ.im|))) ?_ (le_of_eq (by field_simp; ring))
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hrs.trans hs) (by positivity))
    h₁ (norm_nonneg _) (by positivity)) h₂ (norm_nonneg _) (by positivity)

theorem centered_re (h : RiemannHypothesis) {ρ : ℂ}
    (hρ : zetaEntireCompletion ρ = 0) : (centered ρ).re = 0 := by
  have he := riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp h ρ
    (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hρ)
  norm_num [centered, he]

private theorem zeta_bands :
    ∃ B > (0 : ℝ), ∀ (v : ℝ) (V : Finset ℂ), (∀ z ∈ V, zetaEntireCompletion z = 0) →
      (∀ z ∈ V, |z.im - v| ≤ 1) →
      ∑ z ∈ V, (zetaZeroMult z : ℝ) ≤ B * Real.log (|v| + 2) := by
  obtain ⟨B, hB, hb⟩ := exists_sum_analyticOrderNatAt_LFunction_le_mul_log
  refine ⟨B, hB, fun v V hV hv ↦ ?_⟩
  have hz (z : ℂ) (h : z ∈ V) := re_mem_Ioo_of_zetaEntireCompletion_eq_zero (hV z h)
  have he := hb (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    v V fun z h ↦ ⟨Ioo_subset_Icc_self (hz z h), hv z h⟩
  rw [DirichletCharacter.LFunction_modOne_eq] at he
  simp only [Nat.cast_one, one_mul] at he
  refine le_trans (Finset.sum_le_sum fun z h ↦ le_of_eq ?_) he
  rw [zetaZeroMult_eq_analyticOrderNatAt_riemannZeta (Gammaℝ_ne_zero_of_re_pos (hz z h).1)]

/-- A Selberg-type mean-square upper bound for every finite truncation of
the mixed Riesz difference. The scale `T` is inverse to the relative width. -/
theorem exists_integral_energy_amplitude_le (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ {r s L T : ℝ}, 1 ≤ r → r ≤ s → s ≤ 2 → 0 < L → 2 ≤ T →
      T * (s - 1) ≤ 1 → ∀ (S : Finset ℂ), (∀ z ∈ S, zetaEntireCompletion z = 0) →
      (∫ x in (0 : ℝ)..L, energy S centered (amplitude r s) L x) ≤
        L ^ 2 * (C * ((1 + Real.log T) ^ 2 / T ^ 3)) := by
  obtain ⟨B, hB, hb⟩ := zeta_bands
  refine ⟨131072 * B ^ 2, by positivity, fun {r s L T} hr hrs hs hL hT ht S hS ↦ ?_⟩
  have he := integral_energy_le (S := S) (a := centered)
    (fun z hz ↦ centered_re h (hS z hz)) (amplitude r s) hL
  have him (z : ℂ) : (centered z).im = z.im := by norm_num [centered]
  simp only [him] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg L))
  refine pair_sum_le (m := fun z ↦ (zetaZeroMult z : ℝ))
    hB.le hT (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ norm_nonneg _) ?_ ?_
  · exact fun z hz ↦ norm_amplitude_le (two_pos.trans_le hT) hr hrs hs ht
      (re_mem_Ioo_of_zetaEntireCompletion_eq_zero (hS z hz)).2.le
  · exact fun v V hv ↦ hb v V (fun z hz ↦ hS z (hv hz))

private noncomputable abbrev Spectrum := (MeromorphicOn.divisor zetaEntireCompletion univ).support

private theorem spectrum_zero (ρ : Spectrum) : zetaEntireCompletion (ρ : ℂ) = 0 :=
  (differentiable_zetaEntireCompletion.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop

private theorem mixed_single {x r s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (ρ : ℂ) :
    let g (y : ℝ) := ((MeromorphicOn.divisor zetaEntireCompletion univ ρ).toNat : ℂ) /
      (ρ * (1 - ρ)) * (y : ℂ) ^ ρ
    mixedRiesz g x r s / (x : ℂ) ^ (1 / 2 : ℂ) =
      amplitude r s ρ * (x : ℂ) ^ centered ρ := by
  intro g
  unfold mixedRiesz g amplitude centered
  rw [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion, ofReal_mul (x * s) r,
    ofReal_mul_cpow (mul_nonneg hx.le hs), ofReal_mul x s, ofReal_mul_cpow hx.le,
    ofReal_mul x r, ofReal_mul_cpow hx.le, cpow_sub _ _ (ofReal_ne_zero.mpr hx.ne')]
  ring

private noncomputable def osc (r s : ℝ) (ρ : Spectrum) (x : ℝ) :=
  amplitude r s ρ * (x : ℂ) ^ centered ρ

private theorem hasSum_osc (h : RiemannHypothesis) {x r s : ℝ}
    (hx : 0 < x) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    HasSum (fun ρ ↦ osc r s ρ x) (mixedRiesz (rieszZeroSeries zetaEntireCompletion)
      x r s / (x : ℂ) ^ (1 / 2 : ℂ)) := by
  have hz (ρ : ℂ) (hρ : zetaEntireCompletion ρ = 0) : ρ.re = 1 / 2 :=
    riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp h ρ
      (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hρ)
  have ht (y : ℝ) (hy : 0 ≤ y) :
      Summable (fun ρ : (MeromorphicOn.divisor zetaEntireCompletion univ).support ↦
        ((MeromorphicOn.divisor zetaEntireCompletion univ ρ).toNat : ℂ) /
          (ρ * (1 - ρ)) * (y : ℂ) ^ (ρ : ℂ)) := by
    refine Summable.of_norm ?_
    refine ((orderLE_zetaEntireCompletion.summable_norm_divisor_div_mul_one_sub
      differentiable_zetaEntireCompletion one_lt_two).mul_right (y ^ (1 / 2 : ℝ))).congr
        fun ρ ↦ ?_
    have he := hz ρ
      ((differentiable_zetaEntireCompletion.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_nonneg hy (by rw [he]; norm_num), he]
  have hxs := mul_nonneg hx.le hs
  have hw := ((ht (x * s * r) (mul_nonneg hxs hr)).hasSum.sub
    ((ht (x * s) hxs).hasSum.mul_left (r : ℂ))).sub
    ((ht (x * r) (mul_nonneg hx.le hr)).hasSum.sub ((ht x hx.le).hasSum.mul_left (r : ℂ)))
  simp only [mixedRiesz, rieszZeroSeries_def]
  refine (hw.div_const ((x : ℂ) ^ (1 / 2 : ℂ))).congr_fun ?_
  exact fun ρ ↦ (mixed_single hx hs (r := r) ρ).symm

private theorem norm_osc (h : RiemannHypothesis) (r s : ℝ) (ρ : Spectrum)
    {x : ℝ} (hx : 0 < x) : ‖osc r s ρ x‖ = ‖amplitude r s ρ‖ := by
  rw [osc, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, centered_re h (spectrum_zero ρ),
    Real.rpow_zero, mul_one]

/-- One finite set approximates the normalized difference to any requested
accuracy, simultaneously at all positive arguments. -/
theorem exists_approximation_mixed (h : RiemannHypothesis) {r s ε : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ S : Finset ℂ, (∀ z ∈ S, zetaEntireCompletion z = 0) ∧ ∀ x : ℝ, 0 < x →
      ‖mixedRiesz (rieszZeroSeries zetaEntireCompletion) x r s‖ ≤
        √x * (‖wave S centered (amplitude r s) x‖ + ε) := by
  classical
  have hc := (hasSum_osc h zero_lt_one hr hs).summable.norm
  have hu := tendstoUniformlyOn_tsum (s := Ioi (0 : ℝ)) (f := osc r s) hc
    (fun ρ x hx ↦ le_of_eq ((norm_osc h r s ρ hx).trans (norm_osc h r s ρ zero_lt_one).symm))
  obtain ⟨V, hV⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  refine ⟨V.image Subtype.val, ?_, fun x hx ↦ ?_⟩
  · intro z hz
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hz
    exact spectrum_zero ρ
  have he := hV x hx
  rw [dist_eq_norm, (hasSum_osc h hx hr hs).tsum_eq] at he
  have hk := (norm_sub_norm_le _ _).trans he.le
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at hk
  rw [wave, Finset.sum_image (fun _ _ _ _ he ↦ Subtype.ext he), mul_comm]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mp
  rw [add_comm]
  exact sub_le_iff_le_add.mp hk

end TauCeti.LFunctions
