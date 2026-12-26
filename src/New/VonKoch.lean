/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.RealCutoff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.OneSided
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses.HalfPlane
import TauCeti.NumberTheory.LSeries.RiemannZeta.ContourShift
import TauCeti.NumberTheory.LSeries.RiemannZeta.ZeroSum.Bounds

/-!
# From a zero-free half-plane to the von Koch estimate

This variant of the criterion in TauCetiProject/TauCeti#71273 targets the project pin.
The pinned version of Tau Ceti provides contour shifting and Perron inversion. To use
them at the same height, truncate the zero sum at `x / 2` for `x ≥ 4`. The contour can
then be chosen at a safe height `H ∈ [x / 2, x / 2 + 1]`, still at most `x`. This avoids
a change of height in the Perron integral and preserves both logarithms in the error.
-/

public section

open Asymptotics Complex Filter Set
open scoped Real ArithmeticFunction

namespace TauCeti

open LFunctions

-- At this abscissa Perron inversion is uniform in the height through x.
private theorem midpoint_line_bounds {x : ℝ} (hx : 4 ≤ x) :
    let A := 1 + Real.log (2 * ((⌊x⌋₊ : ℝ) + 1 / 2))
    0 < A ∧ A ≤ 4 * Real.log x ∧ x ^ (1 + A⁻¹) ≤ x * Real.exp 1 := by
  let u := 2 * ((⌊x⌋₊ : ℝ) + 1 / 2)
  let A := 1 + Real.log u
  have hx₀ : 0 < x := by linarith
  have hux : x ≤ u := by
    dsimp [u]
    linarith [Nat.lt_floor_add_one x]
  have hu : u ≤ x ^ 2 := by
    dsimp [u]
    nlinarith [Nat.floor_le hx₀.le]
  have hl := Real.one_half_le_log_of_two_le (show 2 ≤ x by linarith)
  have hlo : Real.log x ≤ A := by
    exact (Real.log_le_log hx₀ hux).trans (le_add_of_nonneg_left zero_le_one)
  have hA : 0 < A := by linarith
  refine ⟨hA, ?_, ?_⟩
  · have h := Real.log_le_log (hx₀.trans_le hux) hu
    rw [Real.log_pow, Nat.cast_ofNat] at h
    change A ≤ _
    unfold A
    linarith
  · change x ^ (1 + A⁻¹) ≤ _
    rw [Real.rpow_add hx₀, Real.rpow_one, Real.rpow_def_of_pos hx₀]
    apply mul_le_mul_of_nonneg_left _ hx₀.le
    exact Real.exp_le_exp.mpr (by rw [← div_eq_mul_inv, div_le_one hA]; exact hlo)

private theorem perron_line_eq {x c H : ℝ} (hc : 1 < c) :
    (∫ t in (-H)..H, riemannZetaPerronIntegrand x (c + t * I)) / (2 * π : ℂ) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-H)..H,
        LSeries (fun n ↦ (Λ n : ℂ)) (c + t * I) * perronIntegrand x c t := by
  rw [div_eq_inv_mul, ofReal_mul, ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hs : 1 < ((c : ℂ) + t * I).re := by simpa using hc
  rw [riemannZetaPerronIntegrand_def,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    neg_div, ← logDeriv_apply, perronIntegrand_def]

private theorem exists_perron_psi_half_height :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 4 ≤ x → ∃ c > (1 : ℝ), x ^ c ≤ x * Real.exp 1 ∧
      ∀ H ∈ Icc (x / 2) (x / 2 + 1),
        ‖(∫ t in (-H)..H, riemannZetaPerronIntegrand x (c + t * I)) / (2 * π : ℂ) -
          (Chebyshev.psi x : ℂ)‖ ≤ C * Real.log x ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_truncatedPerron_LSeries_sub_sum_Ioc_floor_le
  refine ⟨32 * C, by positivity, fun {x} hx ↦ ?_⟩
  let A := 1 + Real.log (2 * ((⌊x⌋₊ : ℝ) + 1 / 2))
  obtain ⟨hA, hlog, hpow⟩ := midpoint_line_bounds hx
  have hc : 1 < 1 + A⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr hA)
  refine ⟨_, hc, hpow, ?_⟩
  intro H hH
  have hx₀ : 0 < x := by linarith
  have hH₀ : 0 < H := (half_pos hx₀).trans_le hH.1
  calc
    _ ≤ C * x * A ^ 2 / H := by
      rw [perron_line_eq hc]
      simpa only [Chebyshev.psi, ofReal_sum] using
        h (fun n ↦ (Λ n : ℂ)) (fun _ _ ↦
          (Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le)
          (show 1 ≤ x by linarith) hH₀ (by linarith [hH.2])
    _ ≤ C * x * (4 * Real.log x) ^ 2 / (x / 2) := by
      have hlow := hH.1
      gcongr
    _ = _ := by field_simp; ring

private theorem contour_half_height {x c D : ℝ} (hx : 4 ≤ x) (hD : 0 ≤ D)
    (hpow : x ^ c ≤ x * Real.exp 1) :
    D * Real.log (x / 2 + 2) / (x / 2) *
      (Real.log (x / 2 + 2) * (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)) + x) ≤
        (12 * Real.exp 1 + 4) * D * Real.log x ^ 2 := by
  have hx₀ : 0 < x := by linarith
  have hl := Real.one_half_le_log_of_two_le (show 2 ≤ x by linarith)
  have hl₀ : 0 < Real.log x := by linarith
  have hL : 0 ≤ Real.log (x / 2 + 2) := Real.log_nonneg (by linarith)
  have hLx : Real.log (x / 2 + 2) ≤ Real.log x :=
    Real.log_le_log (by positivity) (by linarith)
  have hinv : (Real.log x)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hl₀).mpr (by linarith)
  have hxx : x ≤ 2 * Real.log x * x := le_mul_of_one_le_left hx₀.le (by linarith)
  calc
    _ ≤ D * Real.log x / (x / 2) *
        (Real.log x * (x * Real.exp 1 * ((2 : ℝ) + 2 ^ 2)) + 2 * Real.log x * x) := by
      gcongr
    _ = _ := by field_simp; ring

private theorem abs_log_trivial_term_le {x : ℝ} (hx : 2 ≤ x) :
    |Real.log (1 - x ^ (-2 : ℤ)) / 2| ≤ 1 := by
  have hx₀ : 0 < x := by linarith
  have hx₂ : 2 ≤ x ^ 2 := by nlinarith
  have hm : x ^ (-2 : ℤ) ≤ (2 : ℝ)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_anti₀ two_pos hx₂
  have hp : 0 < 1 - x ^ (-2 : ℤ) := by linarith
  have hl : (1 - x ^ (-2 : ℤ))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hp two_pos]
    linarith
  have hu := Real.log_nonpos hp.le (sub_le_self 1 (zpow_nonneg hx₀.le (-2 : ℤ)))
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hp], by linarith⟩

-- On the line Re ρ = θ we must retain the factor 1 / ‖ρ‖ as well.
private theorem exists_norm_zero_sum_le_of_zeroFreeRightOf :
    ∃ C > (0 : ℝ), ∀ {θ : ℝ}, ZeroFreeRightOf θ riemannZeta → ∀ {x : ℝ}, 1 ≤ x → ∀ T : ℝ,
      ‖∑ ρ ∈ zetaZerosWithinHeight T, (zetaZeroMult ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * x ^ θ * Real.log (T + 2) ^ 2 := by
  obtain ⟨C, hC, hsum⟩ := exists_sum_zetaZeroMult_mul_inv_norm_le
  refine ⟨C, hC, fun {θ} hθ {x} hx T ↦ ?_⟩
  have hx₀ := zero_lt_one.trans_le hx
  calc
    _ ≤ ∑ ρ ∈ zetaZerosWithinHeight T, x ^ θ * ((zetaZeroMult ρ : ℝ) * ‖ρ‖⁻¹) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
      have hz := (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp
        (mem_zetaZerosWithinHeight.mp hρ).1).1
      have hre : ρ.re ≤ θ :=
        le_of_not_gt fun h ↦ zeroFreeRightOf_riemannZeta_iff.mp hθ ρ h hz
      rw [norm_mul, Complex.norm_natCast, norm_div, norm_cpow_eq_rpow_re_of_pos hx₀,
        div_eq_mul_inv, mul_left_comm (x ^ θ)]
      gcongr
    _ ≤ x ^ θ * (C * Real.log (T + 2) ^ 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum T) (by positivity)
    _ = _ := by ring

-- Both estimates use the same integral. No exclusion of a prime power at x is needed.
private theorem exists_norm_psi_sub_half_height_main_le :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 4 ≤ x →
      ‖(Chebyshev.psi x : ℂ) - ((x : ℂ) - Real.log (2 * π) -
          ∑ z ∈ zetaZerosWithinHeight (x / 2), (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z) -
          (1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ))‖ ≤
        C * Real.log x ^ 2 := by
  obtain ⟨C, hC, hprime⟩ := exists_perron_psi_half_height
  obtain ⟨D, hD, hshift⟩ := exists_norm_integral_riemannZeta_perron_div_sub_residue_le
  refine ⟨C + (12 * Real.exp 1 + 4) * D, by positivity, fun {x} hx ↦ ?_⟩
  obtain ⟨c, hc, hpow, hψ⟩ := hprime hx
  obtain ⟨H, hH, hres⟩ := hshift (x / 2) (by linarith)
  have hp := hψ H hH
  rw [norm_sub_rev] at hp
  have hr := (hres (show 1 < x by linarith) hc).trans (contour_half_height hx hD.le hpow)
  rw [add_mul (a := C)]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hp hr)

private theorem exists_norm_psi_sub_add_zero_sum_le :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 4 ≤ x →
      ‖↑(Chebyshev.psi x - x) +
        ∑ z ∈ zetaZerosWithinHeight (x / 2), (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)‖ ≤
        C * Real.log x ^ 2 := by
  obtain ⟨C, hC, hmain⟩ := exists_norm_psi_sub_half_height_main_le
  let A := Real.log (2 * π)
  refine ⟨C + 4 * (|A| + 1), by positivity, fun {x} hx ↦ ?_⟩
  have hx₂ : 2 ≤ x := by linarith
  let S := ∑ z ∈ zetaZerosWithinHeight (x / 2), (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)
  let B := (1 / 2 : ℂ) * (Real.log (1 - x⁻¹ ^ 2) : ℂ)
  have hB : ‖B‖ ≤ 1 := by
    have h : B = (↑(Real.log (1 - x ^ (-2 : ℤ)) / 2) : ℂ) := by
      dsimp only [B]
      rw [zpow_neg, zpow_ofNat, ← inv_pow, ofReal_div, ofReal_ofNat]
      ring
    rw [h, Complex.norm_real, Real.norm_eq_abs]
    exact abs_log_trivial_term_le hx₂
  calc
    _ = ‖((Chebyshev.psi x : ℂ) - (x - A - S - B)) - A - B‖ := by
      rw [ofReal_sub]
      change ‖(Chebyshev.psi x : ℂ) - x + S‖ = _
      congr 1
      ring
    _ ≤ C * Real.log x ^ 2 + |A| + 1 :=
      norm_sub_le_of_le (norm_sub_le_of_le (hmain hx) (by simp)) hB
    _ ≤ _ := by
      have hlog : 1 ≤ 4 * Real.log x ^ 2 := by
        nlinarith [Real.one_half_le_log_of_two_le hx₂]
      linarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ |A| + 1 by positivity)]

/-- A single implied constant works for every nonnegative boundary exponent and
every real cutoff at least two. -/
theorem exists_abs_psi_sub_self_le_of_zeroFreeRightOf :
    ∃ C > (0 : ℝ), ∀ {θ : ℝ}, 0 ≤ θ → ZeroFreeRightOf θ riemannZeta →
      ∀ {x : ℝ}, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x ^ θ * Real.log x ^ 2 := by
  obtain ⟨A, hA, hform⟩ := exists_norm_psi_sub_add_zero_sum_le
  obtain ⟨B, hB, hsum⟩ := exists_norm_zero_sum_le_of_zeroFreeRightOf
  let M := Chebyshev.psi 4 + 4
  have hM : 0 ≤ M := add_nonneg (Chebyshev.psi_nonneg _) (by norm_num)
  refine ⟨max (4 * M) (A + B), (add_pos hA hB).trans_le (le_max_right ..), ?_⟩
  intro θ hθ hz x hx
  have hx₁ := one_lt_two.le.trans hx
  have hx₀ := zero_le_one.trans hx₁
  have hpow := Real.one_le_rpow hx₁ hθ
  by_cases hx₄ : 4 ≤ x
  · have hlog : Real.log (x / 2 + 2) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by linarith)
    let S := ∑ z ∈ zetaZerosWithinHeight (x / 2), (zetaZeroMult z : ℂ) * ((x : ℂ) ^ z / z)
    calc
      _ = ‖(↑(Chebyshev.psi x - x) + S) - S‖ := by
        rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ A * Real.log x ^ 2 + B * x ^ θ * Real.log (x / 2 + 2) ^ 2 :=
        norm_sub_le_of_le (hform hx₄) (hsum hz hx₁ _)
      _ ≤ A * x ^ θ * Real.log x ^ 2 + B * x ^ θ * Real.log x ^ 2 := by
        have : 0 ≤ Real.log (x / 2 + 2) := Real.log_nonneg (by linarith)
        have : A ≤ A * x ^ θ := le_mul_of_one_le_right hA.le hpow
        gcongr
      _ = (A + B) * x ^ θ * Real.log x ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right ..
  · have hl : 1 ≤ 4 * Real.log x ^ 2 := by
      nlinarith [Real.one_half_le_log_of_two_le hx]
    calc
      _ ≤ M := by
        rw [abs_le]
        have h := Chebyshev.psi_mono (le_of_not_ge hx₄)
        unfold M
        constructor <;> linarith [Chebyshev.psi_nonneg x]
      _ ≤ 4 * M * Real.log x ^ 2 := by linarith [mul_le_mul_of_nonneg_left hl hM]
      _ ≤ 4 * M * x ^ θ * Real.log x ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hpow) (sq_nonneg _)
      _ ≤ _ := by gcongr; exact le_max_left ..

private theorem rpow_mul_log_sq_isBigO_rpow {θ σ : ℝ} (h : θ < σ) :
    (fun x : ℝ ↦ x ^ θ * Real.log x ^ 2) =O[atTop] (fun x ↦ x ^ σ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr h)).isBigO
  refine ((isBigO_refl (fun x : ℝ ↦ x ^ θ) atTop).mul hlog).congr' ?_ ?_
  · filter_upwards with x
    rw [Real.rpow_two]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx, add_sub_cancel]

/-- The zero-free half-plane criterion at any nonnegative exponent. A bound at the
boundary implies a one-sided bound at every larger exponent, which suffices for the
converse since the half-plane is open. -/
theorem zeroFreeRightOf_riemannZeta_iff_psi_sub_self_isBigO {θ : ℝ} (hθ : 0 ≤ θ) :
    ZeroFreeRightOf θ riemannZeta ↔ (fun x ↦ Chebyshev.psi x - x) =O[atTop]
      (fun x : ℝ ↦ x ^ θ * Real.log x ^ 2) := by
  constructor
  · intro hz
    obtain ⟨C, _, h⟩ := exists_abs_psi_sub_self_le_of_zeroFreeRightOf
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x ^ θ * Real.log x ^ 2 by
      have : 0 ≤ x := by linarith
      positivity), ← mul_assoc]
    exact h hθ hz hx
  · intro h
    rw [← zeroFreeRightOf_dedekindZetaC_rat_iff, zeroFreeRightOf_iff_forall_gt]
    intro σ hσ
    obtain ⟨C, hC⟩ := isBigO_iff.mp (h.trans (rpow_mul_log_sq_isBigO_rpow hσ))
    apply zeroFreeRightOf_dedekindZetaC_of_eventually_neg_rpow_le_primePsi_sub ℚ
      (C := C) (hθ.trans hσ.le)
    filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx₀ σ)] at hx
    rw [primePsi_rat_univ]
    exact (abs_le.mp hx).1

/-- **Von Koch's criterion.** The Riemann hypothesis is equivalent to a square-root error
with two logarithms for the inclusive Chebyshev function. -/
theorem riemannHypothesis_iff_psi_sub_self_isBigO :
    RiemannHypothesis ↔ (fun x ↦ Chebyshev.psi x - x) =O[atTop]
      (fun x : ℝ ↦ √x * Real.log x ^ 2) := by
  simp only [Real.sqrt_eq_rpow, riemannHypothesis_iff_zeroFreeRightOf,
    zeroFreeRightOf_riemannZeta_iff_psi_sub_self_isBigO (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

/-- Under RH the error in `ψ(x)` is of order at most `x ^ (1/2 + ε)` for every
positive `ε`, by absorbing the logarithms into the extra power of `x`. -/
theorem psi_sub_self_isBigO_of_riemannHypothesis (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun x ↦ Chebyshev.psi x - x) =O[atTop] (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  have hψ := riemannHypothesis_iff_psi_sub_self_isBigO.mp h
  simp only [Real.sqrt_eq_rpow] at hψ
  exact hψ.trans (rpow_mul_log_sq_isBigO_rpow (lt_add_of_pos_right _ hε))

end TauCeti
