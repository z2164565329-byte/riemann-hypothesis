/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import PrimeWindow
public import Cramer
import Bridge.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth

/-!
# A multiplicative trapezoid for the first Riesz sum

The mixed difference with ratios `r` and `s` has a flat part between `xr`
and `xs`. Its cost on the critical line is bounded by a combination of
two exact square weights, with no truncation of the series over zeros.
-/

public section

namespace TauCeti

/-- The coefficient of the first dilation is chosen to kill the linear term.
The second difference then cancels the remaining constant. -/
@[expose] noncomputable def mixedRiesz (F : ℝ → ℂ) (x r s : ℝ) : ℂ :=
  (F (x * s * r) - (r : ℂ) * F (x * s)) - (F (x * r) - (r : ℂ) * F x)

/-- A square weight on the critical line, written in terms of the zero series. -/
@[expose] noncomputable def squareWeight (F : ℝ → ℂ) (r : ℝ) : ℝ :=
  (r + 1) * (F 1).re - 2 * (F r).re

namespace LFunctions

section

open Complex Filter Set
open scoped ComplexConjugate

private theorem norm_sub_sq_real {z : ℂ} {r : ℝ} (hz : ‖z‖ ^ 2 = r) :
    ‖z - 1‖ ^ 2 = r + 1 - 2 * z.re := by
  rw [← hz, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, sub_zero]
  ring

private theorem norm_mixed_polynomial {w v : ℂ} {r s : ℝ} (hw : ‖w‖ ^ 2 = r)
    (hv : ‖v‖ ^ 2 = s) :
    ‖(w - (r : ℂ)) * (v - 1)‖ ≤
      Real.sqrt r * ((r + 1 - 2 * w.re) + (s + 1 - 2 * v.re) / 4) := by
  have he : w - (r : ℂ) = -w * conj (w - 1) := by
    have hr : (r : ℂ) = w * conj w := by rw [← hw, Complex.mul_conj']; simp
    rw [map_sub, map_one, hr]
    ring
  rw [he, norm_mul, norm_mul, norm_neg, norm_conj, mul_assoc, ← norm_sub_sq_real hw,
    ← norm_sub_sq_real hv, ← hw, Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖w - 1‖ - ‖v - 1‖ / 2)])
    (norm_nonneg _)

private theorem norm_mixed_critical_term {x r s : ℝ} {ρ : ℂ} (m : ℕ)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) (hρ : ρ.re = 1 / 2) :
    let g (y : ℝ) := (m : ℂ) / (ρ * (1 - ρ)) * (y : ℂ) ^ ρ
    ‖mixedRiesz g x r s‖ ≤ Real.sqrt (x * r) * (squareWeight g r + squareWeight g s / 4) := by
  intro g
  have hne : ρ.re ≠ 0 := by rw [hρ]; norm_num
  have hc : 1 - ρ = conj ρ := by
    apply Complex.ext <;> norm_num [hρ]
  let a := (m : ℝ) / ‖ρ‖ ^ 2
  have ha : (m : ℂ) / (ρ * (1 - ρ)) = a := by
    rw [hc, Complex.mul_conj']
    simp [a]
  let w := (r : ℂ) ^ ρ
  let v := (s : ℂ) ^ ρ
  have hw : ‖w‖ ^ 2 = r := by
    unfold w
    rw [norm_cpow_eq_rpow_re_of_nonneg hr hne, hρ, ← Real.sqrt_eq_rpow, Real.sq_sqrt hr]
  have hv : ‖v‖ ^ 2 = s := by
    unfold v
    rw [norm_cpow_eq_rpow_re_of_nonneg hs hne, hρ, ← Real.sqrt_eq_rpow, Real.sq_sqrt hs]
  have he : mixedRiesz g x r s =
      (a : ℂ) * (x : ℂ) ^ ρ * ((w - (r : ℂ)) * (v - 1)) := by
    unfold mixedRiesz g w v
    rw [ha, ofReal_mul (x * s) r, ofReal_mul_cpow (mul_nonneg hx hs),
      ofReal_mul x s, ofReal_mul_cpow hx, ofReal_mul x r, ofReal_mul_cpow hx]
    ring
  rw [he, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg
      (by unfold a; positivity : 0 ≤ a), norm_cpow_eq_rpow_re_of_nonneg hx hne, hρ,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hx]
  refine (mul_le_mul_of_nonneg_left (norm_mixed_polynomial hw hv)
    (by unfold a; positivity : 0 ≤ a * Real.sqrt x)).trans_eq ?_
  simp only [squareWeight, g, ha, ofReal_one, one_cpow, mul_one, ofReal_re, mul_re, ofReal_im,
    zero_mul, sub_zero]
  unfold w v
  ring

/-- The absolute cost of a mixed difference on RH. The two square weights
come from the comparison `a b ≤ a² + b² / 4` at each individual zero. -/
theorem norm_mixedRiesz_zeroSeries_le_of_riemannHypothesis (h : RiemannHypothesis)
    {x r s : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let Z := rieszZeroSeries zetaEntireCompletion
    ‖mixedRiesz Z x r s‖ ≤ Real.sqrt (x * r) *
      (squareWeight Z r + squareWeight Z s / 4) := by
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
  have hxs := mul_nonneg hx hs
  have hw := ((ht (x * s * r) (mul_nonneg hxs hr)).hasSum.sub
    ((ht (x * s) hxs).hasSum.mul_left (r : ℂ))).sub
    ((ht (x * r) (mul_nonneg hx hr)).hasSum.sub ((ht x hx).hasSum.mul_left (r : ℂ)))
  have hb := ((((Complex.hasSum_re (ht 1 zero_le_one).hasSum).mul_left (r + 1)).sub
    ((Complex.hasSum_re (ht r hr).hasSum).mul_left 2)).add
    ((((Complex.hasSum_re (ht 1 zero_le_one).hasSum).mul_left (s + 1)).sub
    ((Complex.hasSum_re (ht s hs).hasSum).mul_left 2)).div_const 4)).mul_left (Real.sqrt (x * r))
  intro Z
  simp only [mixedRiesz, squareWeight, Z, rieszZeroSeries_def]
  refine le_of_tendsto_of_tendsto hw.norm hb (Eventually.of_forall fun S ↦ ?_)
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
  have hρ := (differentiable_zetaEntireCompletion.analyticAt _).apply_eq_zero_of_divisor_ne_zero
    ρ.prop
  exact norm_mixed_critical_term _ hx hr hs (hz _ hρ)

end

end LFunctions

section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

private theorem riesz_ramp_le {x r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n) :
    (if n ≤ ⌊x⌋₊ then r - 1 else 0) ≤
      max (x * r / n - 1) 0 - r * max (x / n - 1) 0 ∧
    max (x * r / n - 1) 0 - r * max (x / n - 1) 0 ≤ r - 1 := by
  simp only [← div_mul_eq_mul_div, Nat.le_floor_iff' hn.ne', ← one_le_div (Nat.cast_pos.mpr hn)]
  split_ifs with hu
  · rw [max_eq_left (sub_nonneg.mpr hu),
      max_eq_left (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hu hr))]
    constructor <;> linarith
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hu)), mul_zero, sub_zero]
    refine ⟨le_max_right .., max_le ?_ (sub_nonneg.mpr hr)⟩
    linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hu) (zero_le_one.trans hr)]

private theorem rieszSum_vonMangoldt_re {x : ℝ} {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    (rieszSum (fun n ↦ (Λ n : ℂ)) x).re =
      ∑ n ∈ Icc 1 N, Λ n * max (x / n - 1) 0 := by
  rw [rieszSum_eq_sum_max_of_floor_le _ hN]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem rieszSum_vonMangoldt_re_nonneg (x : ℝ) :
    0 ≤ (rieszSum (fun n ↦ (Λ n : ℂ)) x).re := by
  rw [rieszSum_vonMangoldt_re le_rfl]
  exact sum_nonneg fun _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_right ..)

/-- The ramp difference is constant up to `x`, then decreases to zero by `xr`. -/
theorem rieszSum_dilate_mem_Icc {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    let S := rieszSum (fun n ↦ (Λ n : ℂ))
    (S (x * r) - (r : ℂ) * S x).re ∈ Set.Icc ((r - 1) * ψ x) ((r - 1) * ψ (x * r)) := by
  intro S
  let N := ⌊x * r⌋₊
  have hN : ⌊x⌋₊ ≤ N := Nat.floor_mono (le_mul_of_one_le_right hx hr)
  have h₁ : (Icc 1 N).filter (fun n ↦ n ≤ ⌊x⌋₊) = Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  have h₂ : Icc 1 N = Ioc 0 ⌊x * r⌋₊ := by
    ext n
    simp only [mem_Icc, mem_Ioc, N]
    omega
  unfold S
  rw [Set.mem_Icc, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, rieszSum_vonMangoldt_re (le_refl N), rieszSum_vonMangoldt_re hN,
    Chebyshev.psi, Chebyshev.psi, ← h₁, ← h₂, sum_filter, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun n hn ↦ ?_
    have h := mul_le_mul_of_nonneg_left (riesz_ramp_le (x := x) hr (mem_Icc.mp hn).1).1
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    split_ifs at h ⊢ <;> linarith
  · refine sum_le_sum fun n hn ↦ ?_
    have h := mul_le_mul_of_nonneg_left (riesz_ramp_le (x := x) hr (mem_Icc.mp hn).1).2
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    linarith

/-- The full increase of `ψ` on the flat part is dominated by the trapezoid. -/
theorem psi_sub_le_mixedRiesz_re {x r s : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    let S := rieszSum (fun n ↦ (Λ n : ℂ))
    (r - 1) * (ψ (x * s) - ψ (x * r)) ≤ (mixedRiesz S x r s).re := by
  intro S
  rw [mul_sub, mixedRiesz, Complex.sub_re]
  exact sub_le_sub (rieszSum_dilate_mem_Icc (mul_nonneg hx (zero_le_one.trans hs)) hr).1
    (rieszSum_dilate_mem_Icc hx hr).2

end

end TauCeti
