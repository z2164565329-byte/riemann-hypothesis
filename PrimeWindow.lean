/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Bridge.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
public import Bridge.NumberTheory.LSeries.RiemannZeta.FirstRieszSum
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
public import Mathlib.NumberTheory.Chebyshev
import all Bridge.Analysis.SpecialFunctions.Gamma.LogDeriv.Riesz
import Bridge.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import all Cramer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.NormNum.Prime
import Main

/-!
# An explicit prime gap and a count in the same short interval

The last five results apply the community proof of the Riemann hypothesis.
The main input is an exact zero weight for a geometric window. We evaluate
it below the first prime and bound higher prime powers locally. The finite
part is a chain of 69 prime endpoints checked in Lean.

Prepared by z2164565329-byte with OpenAI Codex. The endpoint calculations
and the zero weight use TauCetiProject/TauCeti#72915. The geometric prime
sum lemma is from Cramer.lean, which includes TauCetiProject/TauCeti#72844.
-/

public section

/-! ## Negative even poles and their contribution at one -/

section

open Complex MeasureTheory Set

namespace TauCeti

/-- The absolute sum at one is the norm of the correction there, since every
pole contributes a negative real number. This gives the optimal uniform
coefficient for decay on the closed ray starting at one. -/
theorem norm_rieszGammaCorrection_le {a d y : ℝ} (ha : 0 < a) (hd : 0 < d) (hy : 1 ≤ y) :
    ‖rieszGammaCorrection a d y‖ ≤ ‖rieszGammaCorrection a d 1‖ * y ^ (-a) := by
  have he : rieszGammaCorrection a d 1 = -((∑' n, |gammaWeight a d n| : ℝ) : ℂ) := by
    rw [rieszGammaCorrection_def, Complex.ofReal_tsum, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [abs_of_nonneg (by unfold gammaWeight; positivity : 0 ≤ gammaWeight a d n)]
    simp [gammaWeight, neg_div]
  rw [he, norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)]
  rw [rieszGammaCorrection_def, ← tsum_mul_right]
  apply (norm_tsum_le_tsum_norm (summable_rieszGammaCorrection ha hd hy).norm).trans
  refine Summable.tsum_le_tsum ?_ (summable_rieszGammaCorrection ha hd hy).norm
    ((summable_gammaWeight ha hd).abs.mul_right _)
  intro n
  simpa [gammaWeight, div_eq_mul_inv, mul_comm] using norm_gammaTerm_le (a := a) hd.le hy n

open Real in
private theorem hasSum_even_pole_correction {u : ℝ} (hu : u ≠ 0) (h : |u| < 1) :
    HasSum (fun n : ℕ ↦ -(u ^ (2 * (n + 1))) / ((2 + 2 * n) * (2 + 2 * n + 1)))
      (((Real.log (1 + u) - Real.log (1 - u)) / u + Real.log (1 - u ^ 2)) / 2 - 1) := by
  have hodd := (hasSum_nat_add_iff' 1).mpr
    (Real.hasSum_log_sub_log_of_abs_lt_one h)
  have heven := Real.hasSum_pow_div_log_of_abs_lt_one
    (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) h (by decide : 2 ≠ 0))
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, one_div, inv_one, mul_one,
    pow_one] at hodd
  convert ((hodd.div_const u).sub heven).div_const 2 using 1
  · ext n
    rw [pow_succ u (2 * (n + 1)), ← pow_mul]
    push_cast
    field_simp
    ring
  · field_simp
    ring

private theorem rieszGammaCorrection_two_of_one_lt {y : ℝ} (hy : 1 < y) :
    rieszGammaCorrection 2 2 y =
      ((((y + 1) * Real.log (y + 1) - (y - 1) * Real.log (y - 1)) / 2 -
        Real.log y - 1 : ℝ) : ℂ) := by
  have hy₀ := zero_lt_one.trans hy
  have h := hasSum_even_pole_correction (inv_pos.mpr hy₀).ne'
    ((abs_of_pos (inv_pos.mpr hy₀)).trans_lt (inv_lt_one_of_one_lt₀ hy))
  have hlog : Real.log (1 - y⁻¹ ^ 2) =
      Real.log (1 + y⁻¹) + Real.log (1 - y⁻¹) := by
    rw [← Real.log_mul (by positivity) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hy)).ne']
    congr 1
    ring
  rw [hlog, show 1 + y⁻¹ = (y + 1) / y by field_simp,
    show 1 - y⁻¹ = (y - 1) / y by field_simp,
    Real.log_div (by positivity) hy₀.ne', Real.log_div (sub_pos.mpr hy).ne' hy₀.ne'] at h
  rw [rieszGammaCorrection_def]
  refine (tsum_congr ?_).trans ((Complex.hasSum_ofReal.mpr h).tsum_eq.trans ?_)
  · intro n
    have hp : (↑(2 + 2 * (n : ℝ)) : ℂ) = ↑(2 * (n + 1) : ℕ) := by
      push_cast
      ring
    rw [hp, cpow_neg, cpow_natCast]
    push_cast
    rw [inv_pow]
    ring
  · congr 1
    rw [div_inv_eq_mul]
    ring

/-- The contribution of the negative even poles in the Riemann zeta
explicit formula. Continuity at one gives the value at the singular endpoint. -/
theorem rieszGammaCorrection_two {y : ℝ} (hy : 1 ≤ y) :
    rieszGammaCorrection 2 2 y =
      ((((y + 1) * Real.log (y + 1) - (y - 1) * Real.log (y - 1)) / 2 -
        Real.log y - 1 : ℝ) : ℂ) := by
  have h : EqOn (rieszGammaCorrection 2 2) (fun t : ℝ ↦
      ((((t + 1) * Real.log (t + 1) - (t - 1) * Real.log (t - 1)) / 2 -
        Real.log t - 1 : ℝ) : ℂ)) (Ioi 1) :=
    fun _ ht ↦ rieszGammaCorrection_two_of_one_lt ht
  refine h.of_subset_closure (continuousOn_rieszGammaCorrection (by norm_num) (by norm_num))
    ?_ Ioi_subset_Ici_self (by rw [closure_Ioi]) hy
  have hp := Real.continuous_mul_log.comp (continuous_id'.add (continuous_const (y := (1 : ℝ))))
  have hm := Real.continuous_mul_log.comp (continuous_id'.sub (continuous_const (y := (1 : ℝ))))
  exact Complex.continuous_ofReal.comp_continuousOn
    ((((hp.sub hm).div_const 2).continuousOn.sub
      (Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx).ne')).sub continuousOn_const)

end TauCeti

end

/-!
## The reciprocal square sum of the nontrivial zeta zeros

At the left endpoint of the first Riesz formula the prime side vanishes.
The pole at one, the constant term at zero and the negative even poles then
give the full sum of `1 / (ρ * (1 - ρ))`, with multiplicities and absolute
convergence. On the critical line this gives the inverse square norm sum.
The same identity at a variable argument controls the absolute weight of
a geometric prime window under the Riemann hypothesis.
-/

section

open Complex Filter Set
open scoped ComplexConjugate

namespace TauCeti.LFunctions

open PrimitiveDirichletCharacter

/-- The gamma correction at one is `log 2 - 1`. Subtracting it from the
endpoint of the Riesz formula combines the two logarithms into `log (4π)`. -/
theorem rieszZeroSeries_zetaEntireCompletion_one :
    rieszZeroSeries zetaEntireCompletion 1 =
      ((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) : ℝ) : ℂ) := by
  have h := rieszRemainder_one_eq_riemannZetaRieszZeroSide (le_refl 1)
  rw [rieszRemainder_one, rieszSum_eq_zero_of_le_one _ le_rfl,
    riemannZetaRieszZeroSide_def, rieszGammaCorrection_two le_rfl,
    Real.log_one, sub_self, zero_mul, show (1 : ℝ) + 1 = 2 by norm_num] at h
  rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.log_mul (by norm_num) (by positivity)]
  push_cast at h ⊢
  linear_combination -h

/-- The sum over nontrivial zeros with multiplicity. This form does not
use the Riemann hypothesis and needs no convention for symmetric truncation. -/
theorem hasSum_zetaZeroMult_div_mul_one_sub :
    HasSum (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℂ) / (ρ * (1 - ρ)))
      ((2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) : ℝ) : ℂ) := by
  rw [← rieszZeroSeries_zetaEntireCompletion_one, rieszZeroSeries_def]
  refine (Function.Injective.hasSum_iff
    (g := fun ρ : (MeromorphicOn.divisor zetaEntireCompletion univ).support ↦ (ρ : ℂ))
    Subtype.val_injective fun ρ hρ ↦ ?_).mp ?_
  · have hz : MeromorphicOn.divisor zetaEntireCompletion univ ρ = 0 := by
      simpa using fun h ↦ hρ ⟨⟨ρ, h⟩, rfl⟩
    simp [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion, hz]
  · simp only [Function.comp_def, zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion,
      ofReal_one, one_cpow, mul_one]
    exact (orderLE_zetaEntireCompletion.summable_norm_divisor_div_mul_one_sub
      differentiable_zetaEntireCompletion one_lt_two).of_norm.hasSum

/-- Under RH the inverse squares of the absolute values of the nontrivial
zeros sum to `2 + γ - log (4π)`, counting both signs of the ordinate. -/
theorem hasSum_zetaZeroMult_div_norm_sq_of_riemannHypothesis (h : RiemannHypothesis) :
    HasSum (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / ‖ρ‖ ^ 2)
      (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) := by
  apply Complex.hasSum_ofReal.mp
  refine hasSum_zetaZeroMult_div_mul_one_sub.congr_fun fun ρ ↦ ?_
  by_cases hρ : zetaZeroMult ρ = 0
  · simp [hρ]
  have he : 1 - ρ = conj ρ := sub_eq_iff_eq_add.mpr
    ((sub_eq_iff_eq_add.mp (one_sub_conj_eq_of_riemannHypothesis h hρ)).trans (add_comm ..))
  rw [he, Complex.mul_conj']
  simp

/-- For `‖z‖² = r`, the two linear factors of the geometric difference
are conjugate up to a factor of `-z`. -/
private theorem norm_geometric_polynomial {z : ℂ} {r : ℝ} (hz : ‖z‖ ^ 2 = r) :
    ‖z * z - (1 + r : ℂ) * z + r‖ = Real.sqrt r * (r + 1 - 2 * z.re) := by
  have hr : (r : ℂ) = z * conj z := by rw [← hz, Complex.mul_conj']; simp
  have hs : ‖z - 1‖ ^ 2 = r + 1 - 2 * z.re := by
    rw [← hz, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, sub_zero]
    ring
  have h : z * z - (1 + r : ℂ) * z + r = -z * (z - 1) * conj (z - 1) := by
    rw [map_sub, map_one, hr]
    ring
  rw [h, norm_mul, norm_mul, norm_neg, Complex.norm_conj, mul_assoc, ← sq, hs, ← hz,
    Real.sqrt_sq (norm_nonneg _)]

private theorem norm_critical_geometric_term {x r : ℝ} {ρ : ℂ} (m : ℕ)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hρ : ρ.re = 1 / 2) :
    let g (y : ℝ) := (m : ℂ) / (ρ * (1 - ρ)) * (y : ℂ) ^ ρ
    ‖g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x‖ =
      Real.sqrt (x * r) * ((r + 1) * (g 1).re - 2 * (g r).re) := by
  intro g
  have hne : ρ.re ≠ 0 := by rw [hρ]; norm_num
  have hc : 1 - ρ = conj ρ := by
    apply Complex.ext <;> norm_num [hρ]
  let a := (m : ℝ) / ‖ρ‖ ^ 2
  have ha : (m : ℂ) / (ρ * (1 - ρ)) = a := by
    rw [hc, Complex.mul_conj']
    simp [a]
  let z := (r : ℂ) ^ ρ
  have hz : ‖z‖ ^ 2 = r := by
    unfold z
    rw [norm_cpow_eq_rpow_re_of_nonneg hr hne, hρ, ← Real.sqrt_eq_rpow, Real.sq_sqrt hr]
  have he : g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x =
      (a : ℂ) * (x : ℂ) ^ ρ * (z * z - (1 + r : ℂ) * z + r) := by
    unfold g z
    rw [ha, ofReal_mul (x * r) r, ofReal_mul_cpow (mul_nonneg hx hr),
      ofReal_mul x r, ofReal_mul_cpow hx]
    ring
  rw [he, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg
      (by unfold a; positivity : 0 ≤ a), norm_cpow_eq_rpow_re_of_nonneg hx hne, hρ,
    ← Real.sqrt_eq_rpow, norm_geometric_polynomial hz, Real.sqrt_mul hx]
  simp only [g, ha, ofReal_one, one_cpow, mul_one, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
  unfold z
  ring

/-- On RH the total absolute cost of a geometric prime window is controlled
by the same zero series evaluated just at `1` and `r`. This avoids cutting the
zero sum at a height depending on the width of the window. -/
theorem norm_rieszZeroSeries_zeta_geometric_le_of_riemannHypothesis (h : RiemannHypothesis)
    {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    let Z := rieszZeroSeries zetaEntireCompletion
    ‖Z (x * r * r) - (1 + r : ℂ) * Z (x * r) + (r : ℂ) * Z x‖ ≤
      Real.sqrt (x * r) * ((r + 1) * (Z 1).re - 2 * (Z r).re) := by
  have hxr := mul_nonneg hx hr
  have hz (ρ : ℂ) (hρ : zetaEntireCompletion ρ = 0) : ρ.re = 1 / 2 :=
    riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp h ρ
      (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hρ)
  have hs (y : ℝ) (hy : 0 ≤ y) :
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
  have hw := ((hs (x * r * r) (mul_nonneg hxr hr)).hasSum.sub
    ((hs (x * r) hxr).hasSum.mul_left (1 + r : ℂ))).add ((hs x hx).hasSum.mul_left (r : ℂ))
  have hb := (((Complex.hasSum_re (hs 1 zero_le_one).hasSum).mul_left (r + 1)).sub
    ((Complex.hasSum_re (hs r hr).hasSum).mul_left 2)).mul_left (Real.sqrt (x * r))
  intro Z
  simp only [Z, rieszZeroSeries_def]
  refine le_of_tendsto_of_tendsto hw.norm hb (Eventually.of_forall fun S ↦ ?_)
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun ρ _ ↦ le_of_eq ?_)
  have hρ := (differentiable_zetaEntireCompletion.analyticAt _).apply_eq_zero_of_divisor_ne_zero
    ρ.prop
  exact norm_critical_geometric_term _ hx hr (hz _ hρ)

end TauCeti.LFunctions

end

/-!
## An explicit bound for a geometric zeta window

Evaluating the first Riesz formula below the first prime turns the exact
critical-line weight into a logarithm of the relative step. This gives a
numerical coefficient without truncating the sum over zeros.
-/

section

open Real
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

open LFunctions PrimitiveDirichletCharacter

/-- For a ratio below two, the Riesz sum at the ratio sees no primes. -/
private theorem window_zero_weight_eq {r : ℝ} (hr : 1 ≤ r) (h₂ : r < 2) :
    let Z := rieszZeroSeries zetaEntireCompletion
    (r + 1) * (Z 1).re - 2 * (Z r).re =
      (r + 1) * log ((r + 1) / 2) + (r - 1) *
        (2 * log r - log (r - 1) - eulerMascheroniConstant - log (2 * π)) := by
  intro Z
  have hs : rieszSum (fun n ↦ (Λ n : ℂ)) r = 0 := by
    have hfloor : ⌊r⌋₊ = 1 := by rw [Nat.floor_eq_iff (by linarith)]; norm_num; exact ⟨hr, h₂⟩
    simp [rieszSum_def, hfloor]
  have he := rieszRemainder_one_eq_riemannZetaRieszZeroSide hr
  rw [rieszRemainder_one, hs, riemannZetaRieszZeroSide_def, rieszGammaCorrection_two hr] at he
  have hre := congrArg Complex.re he
  simp only [Complex.add_re, Complex.zero_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] at hre
  unfold Z
  rw [rieszZeroSeries_zetaEntireCompletion_one, Complex.ofReal_re,
    log_div (by linarith) (by norm_num),
    show 4 * π = 2 * (2 * π) by ring, log_mul (by norm_num) (by positivity)]
  linarith only [hre]

/-- A uniform estimate close to the endpoint. -/
private theorem window_zero_weight_le {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 16) :
    let Z := rieszZeroSeries zetaEntireCompletion
    (1 + δ + 1) * (Z 1).re - 2 * (Z (1 + δ)).re ≤
      δ * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π)) := by
  intro Z
  rw [window_zero_weight_eq (by linarith : 1 ≤ 1 + δ) (by linarith), add_sub_cancel_left]
  have h := log_le_sub_one_of_pos (by positivity : 0 < (1 + δ + 1) / 2)
  have h' := log_le_sub_one_of_pos (by positivity : 0 < 1 + δ)
  linear_combination (1 + δ + 1) * h + 2 * δ * h'

/-- The two negative-even-pole tails have a quadratic decay, with no unknown
constant. -/
private theorem norm_gamma_even_le {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    ‖rieszGammaCorrection 2 2 y‖ ≤ 1 / x ^ 2 := by
  have hy₀ : 0 < y := by linarith
  have h₁ : ‖rieszGammaCorrection 2 2 1‖ ≤ 1 := by
    rw [rieszGammaCorrection_two le_rfl, Complex.norm_real, Real.norm_eq_abs,
      log_one, sub_self, zero_mul, show (1 : ℝ) + 1 = 2 by norm_num]
    exact abs_le.mpr ⟨by linarith [log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  refine (norm_rieszGammaCorrection_le (by norm_num) (by norm_num) (hx.trans hy)).trans ?_
  calc
    _ ≤ 1 * x ^ (-(2 : ℝ)) :=
      mul_le_mul h₁ (rpow_le_rpow_of_nonpos (by linarith) hy (by norm_num)) (by positivity)
        zero_le_one
    _ = _ := by rw [one_mul, rpow_neg (by linarith), rpow_two, one_div]

open Complex in
private theorem norm_gamma_geometric_le {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) (hr₂ : r ≤ 2) :
    let G := rieszGammaCorrection 2 2
    ‖G (x * r * r) - (1 + r : ℂ) * G (x * r) + (r : ℂ) * G x‖ ≤ 6 / x ^ 2 := by
  intro G
  have hxy := le_mul_of_one_le_right (zero_le_one.trans hx) hr
  have hxx := hxy.trans (le_mul_of_one_le_right ((zero_le_one.trans hx).trans hxy) hr)
  have hr₀ := zero_le_one.trans hr
  refine (norm_add_le ..).trans ((add_le_add_left (norm_sub_le ..) _).trans ?_)
  rw [norm_mul, norm_mul, ← ofReal_one, ← ofReal_add, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr₀, abs_of_nonneg (by linarith : 0 ≤ 1 + r)]
  calc
    _ ≤ 1 / x ^ 2 + (1 + 2) * (1 / x ^ 2) + 2 * (1 / x ^ 2) := by
      exact add_le_add (add_le_add (norm_gamma_even_le hx hxx)
        (mul_le_mul (by linarith) (norm_gamma_even_le hx hxy) (norm_nonneg _) (by norm_num)))
        (mul_le_mul hr₂ (norm_gamma_even_le hx le_rfl) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- Geometric differences remove the affine terms in the prime-side
formula. On the critical line the remaining zero weight is explicit. -/
theorem norm_rieszRemainder_geometric_le_of_riemannHypothesis (h : RiemannHypothesis)
    {x δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ) (hd' : δ ≤ 1 / 16) :
    let r := 1 + δ
    let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
    ‖R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x‖ ≤
      √(x * r) * (δ * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π))) +
        6 / x ^ 2 := by
  intro r R
  have hr : 1 ≤ r := by unfold r; linarith
  have hxr := one_le_mul_of_one_le_of_one_le hx hr
  let Z := rieszZeroSeries zetaEntireCompletion
  let G := rieszGammaCorrection 2 2
  have he : R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x =
      (Z (x * r * r) - (1 + r : ℂ) * Z (x * r) + (r : ℂ) * Z x) +
      (G (x * r * r) - (1 + r : ℂ) * G (x * r) + (r : ℂ) * G x) := by
    unfold R Z G
    rw [rieszRemainder_one_eq_riemannZetaRieszZeroSide (one_le_mul_of_one_le_of_one_le hxr hr),
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hxr,
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hx]
    simp only [riemannZetaRieszZeroSide_def]
    ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ?_ (norm_gamma_geometric_le hx hr
    (by unfold r; linarith)))
  exact (norm_rieszZeroSeries_zeta_geometric_le_of_riemannHypothesis h
    (zero_le_one.trans hx) (zero_le_one.trans hr)).trans
      (mul_le_mul_of_nonneg_left (window_zero_weight_le hd hd') (sqrt_nonneg _))

end TauCeti

end

/-!
## Counting higher prime powers in a short interval

If the ratio of the endpoints is at most two, no prime base contributes
twice to the change of `ψ - θ`. Every base that does contribute is at most
the square root of the upper endpoint.
-/

section

open Finset Real
open scoped Chebyshev

namespace Chebyshev

/-- Extend the sum for the prime-power correction to any larger set of primes.
The subtraction inside the cast is natural subtraction. -/
private theorem psi_sub_theta_eq_sum_log_sub_one {x y : ℝ} (hxy : x ≤ y) :
    ψ x - θ x = ∑ p ∈ Nat.primesLE ⌊y⌋₊, ((p.log ⌊x⌋₊ - 1 : ℕ) : ℝ) * log p := by
  rw [psi_eq_psi_coe_floor, psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE,
    ← sum_sub_distrib]
  refine Eq.trans ?_ (sum_subset (Nat.primesLE_mono (Nat.floor_mono hxy)) ?_)
  · refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpx, hp'⟩ := Nat.mem_primesLE.mp hp
    rw [Nat.cast_sub (Nat.log_pos hp'.one_lt hpx), Nat.cast_one, sub_mul, one_mul]
  · intro p hp hpx
    have hlt : ⌊x⌋₊ < p := lt_of_not_ge fun h ↦
      hpx (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hp⟩)
    simp [Nat.log_eq_zero_iff.mpr (Or.inl hlt)]

private theorem log_le_log_add_one_of_le_two_mul {p : ℕ} (hp : p.Prime)
    {x y : ℝ} (h : y ≤ 2 * x) (hy : 0 ≤ y) :
    p.log ⌊y⌋₊ ≤ p.log ⌊x⌋₊ + 1 := by
  have hf : ⌊y⌋₊ < 2 * (⌊x⌋₊ + 1) := by
    have h' : (⌊y⌋₊ : ℝ) < 2 * (⌊x⌋₊ + 1) := by
      linarith [Nat.floor_le hy, Nat.lt_floor_add_one x]
    exact_mod_cast h'
  refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega) (hf.trans_le ?_))
  rw [pow_succ, mul_comm 2]
  exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self hp.one_lt _) hp.two_le

/-- In an interval of ratio at most two, higher prime powers cost at most
`θ (√y)`, uniformly in both endpoints. -/
theorem psi_sub_psi_le_theta_sub_theta_add_theta_sqrt {x y : ℝ} (hx : 1 ≤ x)
    (hxy : x ≤ y) (h : y ≤ 2 * x) : ψ y - ψ x ≤ θ y - θ x + θ (√y) := by
  have hy : 0 ≤ y := by linarith
  have hs : √y ≤ y := sqrt_le_iff.mpr ⟨hy, by nlinarith⟩
  suffices ψ y - θ y - (ψ x - θ x) ≤ θ (√y) by linarith
  rw [psi_sub_theta_eq_sum_log_sub_one (le_refl y), psi_sub_theta_eq_sum_log_sub_one hxy,
    ← sum_sub_distrib, theta_eq_sum_primesLE]
  rw [show Nat.primesLE ⌊√y⌋₊ = (Nat.primesLE ⌊y⌋₊).filter (· ≤ ⌊√y⌋₊) by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    have := Nat.floor_mono hs
    grind, sum_filter]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hpy, hp'⟩ := Nat.mem_primesLE.mp hp
  have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hp'.one_le)
  rw [← sub_mul]
  split_ifs with hps
  · refine mul_le_of_le_one_left hl ?_
    rw [sub_le_iff_le_add]
    exact_mod_cast (show p.log ⌊y⌋₊ - 1 ≤ 1 + (p.log ⌊x⌋₊ - 1) by
      have := log_le_log_add_one_of_le_two_mul hp' h hy
      omega)
  · have hsq : ⌊y⌋₊ < p ^ 2 := lt_of_not_ge fun hle ↦ hps (Nat.le_floor
      (le_sqrt_of_sq_le ((show (p : ℝ) ^ 2 ≤ ⌊y⌋₊ by exact_mod_cast hle).trans (Nat.floor_le hy))))
    have hl' := Nat.log_lt_of_lt_pow' (by decide) hsq
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr (by omega))) hl

end Chebyshev

end

/-!
## A geometric window of width at most `√x log x`

Use the relative step `δ = (log R - 1/8) / R`, with `R = √x ≥ 256`.
The shift pays for the quadratic term in `(1 + δ) ^ 2`. The exact zero
weight leaves enough room to separate higher prime powers from primes.
-/

section

open Real
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

open LFunctions PrimitiveDirichletCharacter

private theorem window_log_size {R : ℝ} (hR : 256 ≤ R) :
    11 / 2 ≤ log R ∧ (log R) ^ 2 ≤ R / 6 := by
  have hr : 0 < R := by linarith
  have hl := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 8)
    (show (2 : ℝ) ^ 8 ≤ R by norm_num; exact hR)
  rw [log_pow, Nat.cast_ofNat] at hl
  have hu : 11 / 2 ≤ log R := by linarith [log_two_gt_d9]
  refine ⟨hu, ?_⟩
  have hs : 16 ≤ √R := le_sqrt_of_sq_le (by norm_num; exact hR)
  have ht := log_le_sub_one_of_pos (by positivity : 0 < √R / 2 ^ 3)
  rw [log_div (by positivity) (by norm_num), log_sqrt hr.le, log_pow, Nat.cast_ofNat] at ht
  have h : log R ≤ 2 / 5 * √R := by linarith [log_two_lt_d9]
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ log R) h 2
  rw [mul_pow, sq_sqrt hr.le] at hh
  linarith

private theorem window_step_le {R δ : ℝ} (hR : 256 ≤ R)
    (hδ : δ * R = log R - 1 / 8) :
    0 < δ ∧ δ ≤ 1 / 32 ∧ δ * log R ≤ 1 / 6 := by
  have hr : 0 < R := by linarith
  obtain ⟨hl, hl'⟩ := window_log_size hR
  have hd : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ * R) hr.le
  have h : δ * log R ≤ 1 / 6 := by
    apply le_of_mul_le_mul_right _ hr
    rw [mul_right_comm, hδ]
    nlinarith
  exact ⟨hd, by nlinarith, h⟩

private theorem log_window_lower {D : ℝ} (hD : 16 / 3 ≤ D) :
    163 / 100 ≤ log D := by
  have h := self_sub_one_le_mul_log (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have h' := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2 * (4 / 3))
    (show (2 : ℝ) ^ 2 * (4 / 3) ≤ D by linarith)
  rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at h'
  linarith [log_two_gt_d9]

private theorem log_two_pi_lower : 69 / 40 ≤ log (2 * π) := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5)
    (show (2 : ℝ) ^ 5 ≤ (2 * π) ^ 2 by nlinarith [pi_gt_three])
  rw [log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  linarith [log_two_gt_d9]

/-- The logarithmic factor in the zero sum pays for the main term up to
`log R - 11/4`. -/
private theorem window_weight_factor {R δ : ℝ} (hR : 256 ≤ R)
    (hδ : δ * R = log R - 1 / 8) :
    1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π) ≤ log R - 11 / 4 := by
  obtain ⟨hd, hd', _⟩ := window_step_le hR hδ
  have h := log_window_lower (show 16 / 3 ≤ δ * R by linarith [(window_log_size hR).1])
  rw [log_mul hd.ne' (by linarith)] at h
  linarith [one_half_lt_eulerMascheroniConstant, log_two_pi_lower]

private theorem window_weight_sqrt {R δ : ℝ} (hR : 256 ≤ R)
    (hδ : δ * R = log R - 1 / 8) :
    √(1 + δ) * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π)) ≤
      δ * R - 5 / 2 := by
  obtain ⟨hd, _, hd'⟩ := window_step_le hR hδ
  have hs : √(1 + δ) ≤ 1 + δ / 2 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hl := (window_log_size hR).1
  calc
    _ ≤ √(1 + δ) * (log R - 11 / 4) :=
      mul_le_mul_of_nonneg_left (window_weight_factor hR hδ) (sqrt_nonneg _)
    _ ≤ (1 + δ / 2) * (log R - 11 / 4) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    _ ≤ _ := by linarith

private theorem psi_geometric_lower {x δ : ℝ} (h : RiemannHypothesis)
    (hx : 65536 ≤ x) (hδ : δ * √x = log (√x) - 1 / 8) :
    249 / 100 * √x < ψ (x * (1 + δ) * (1 + δ)) - ψ x := by
  have hx₀ : 0 < x := by linarith
  have hR : 256 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  obtain ⟨hd, hd', _⟩ := window_step_le hR hδ
  have ht := norm_rieszRemainder_geometric_le_of_riemannHypothesis h (by linarith : 1 ≤ x)
    hd (by linarith)
  have hm := riesz_main_le_psi_geometric (by linarith : 1 ≤ x) (r := 1 + δ) (by linarith)
  dsimp only at ht hm
  rw [add_sub_cancel_left] at hm
  rw [sqrt_mul hx₀.le] at ht
  have hw := mul_le_mul_of_nonneg_left (window_weight_sqrt hR hδ)
    (show 0 ≤ δ * √x by positivity)
  have he : δ * √x * (δ * √x) = x * δ * δ := by
    rw [← sq, mul_pow, sq_sqrt hx₀.le]
    ring
  rw [mul_sub (δ * √x), he] at hw
  have hg : 6 / x ^ 2 < δ * √x / 100 := by
    refine lt_of_lt_of_le (b := 1 / 100) ?_ ?_
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · linarith [(window_log_size hR).1]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [ht, hm, hw, hg]

private theorem window_width {x δ : ℝ} (hx : 65536 ≤ x)
    (hδ : δ * √x = log (√x) - 1 / 8) :
    x * (1 + δ) * (1 + δ) ≤ x + √x * log x := by
  have hx₀ : 0 < x := by linarith
  have hR : 256 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  have hs := pow_le_pow_left₀ (show 0 ≤ δ * √x from mul_nonneg
    (window_step_le hR hδ).1.le (sqrt_nonneg _))
    (show δ * √x ≤ log (√x) by linarith) 2
  rw [mul_pow, sq_sqrt hx₀.le] at hs
  have he := congrArg (fun a ↦ √x * a) hδ
  rw [← mul_assoc, mul_comm (√x) δ, mul_assoc, mul_self_sqrt hx₀.le,
    log_sqrt hx₀.le] at he
  linarith only [hs, he, (window_log_size hR).2, sqrt_nonneg x]

/-- The increase of `ψ` on an explicit short interval, including all prime powers. -/
theorem psi_sub_lower_of_riemannHypothesis (h : RiemannHypothesis) {x : ℝ} (hx : 65536 ≤ x) :
    249 / 100 * √x < ψ (x + √x * log x) - ψ x := by
  let δ := (log (√x) - 1 / 8) / √x
  have hp : 0 < x := by linarith
  have he : δ * √x = log (√x) - 1 / 8 := div_mul_cancel₀ _ (by positivity)
  exact (psi_geometric_lower h hx he).trans_le
    (sub_le_sub_right (Chebyshev.psi_mono (window_width hx he)) _)

private theorem window_size {x : ℝ} (hx : 65536 ≤ x) :
    11 ≤ log x ∧ x + √x * log x ≤ 17 / 16 * x := by
  have hx₀ : 0 < x := by linarith
  have hR : 256 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
  obtain ⟨h₁, h₂⟩ := window_log_size hR
  rw [log_sqrt hx₀.le] at h₁ h₂
  have h : log x ≤ √x / 16 := by nlinarith
  have he := mul_le_mul_of_nonneg_left h (sqrt_nonneg x)
  rw [← mul_div_assoc, mul_self_sqrt hx₀.le] at he
  constructor <;> linarith

/-- On this window the higher prime powers cost less than `(7/5)(33/32) √x`.
The remaining mass is carried by primes. -/
theorem theta_sub_lower_of_riemannHypothesis (h : RiemannHypothesis) {x : ℝ} (hx : 65536 ≤ x) :
    33 / 32 * √x < θ (x + √x * log x) - θ x := by
  obtain ⟨hl, hy⟩ := window_size hx
  have hx₀ : 0 < x := by linarith
  have hxy : x ≤ x + √x * log x := le_add_of_nonneg_right
    (mul_nonneg (sqrt_nonneg _) (by linarith))
  have hψ := Chebyshev.psi_sub_psi_le_theta_sub_theta_add_theta_sqrt
    (by linarith) hxy (by linarith)
  have hθ : θ (√(x + √x * log x)) ≤ 7 / 5 * (33 / 32 * √x) := by
    refine (Chebyshev.theta_le_log4_mul_x (sqrt_nonneg _)).trans ?_
    apply mul_le_mul _ _ (sqrt_nonneg _) (by norm_num)
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
      linarith [log_two_lt_d9]
    · apply sqrt_le_iff.mpr
      rw [mul_pow, sq_sqrt hx₀.le]
      exact ⟨by positivity, by linarith⟩
  linarith [psi_sub_lower_of_riemannHypothesis h hx, sqrt_pos.mpr hx₀]

/-- Every interval `(x, x + √x log x]` with `x ≥ 65536` contains more than
`√x / log x` primes, assuming RH. -/
theorem sqrt_div_log_lt_primeCounting_sub_of_riemannHypothesis
    (h : RiemannHypothesis) {x : ℝ} (hx : 65536 ≤ x) :
    √x / log x < (Nat.primeCounting ⌊x + √x * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨hl, hy⟩ := window_size hx
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have hxy : x ≤ x + √x * log x := le_add_of_nonneg_right (by positivity)
  rw [Chebyshev.primeCounting_sub_eq_card_filter_Ioc hxy]
  refine lt_of_lt_of_le ?_ (Chebyshev.theta_sub_theta_div_log_le_card hy
    (show 1 < 17 / 16 * x by linarith))
  rw [lt_div_iff₀ (log_pos (by linarith))]
  refine lt_of_le_of_lt ?_ (theta_sub_lower_of_riemannHypothesis h hx)
  calc
    _ ≤ √x / log x * (33 / 32 * log x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [log_mul (by norm_num) hx₀.ne']
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 16)]
    _ = _ := by field_simp

end TauCeti

end

/-!
## Primes within a square root times a logarithm for small arguments

For each segment `[p,q)` of the cover, its right endpoint is a prime.
The integer `k` certifies `log p ≥ k / 6` via `2 ^ k ≤ p ^ 4` and
`log 2 ≥ 2 / 3`. There is no need to find consecutive primes.
-/

section

open Real

namespace TauCeti

private def Cover (a b : ℕ) : Prop :=
  ∀ x : ℝ, a ≤ x → x < b → ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + √x * log x

private theorem Cover.join {a b c : ℕ} (hab : Cover a b) (hbc : Cover b c) : Cover a c := by
  intro x hax hxc
  rcases lt_or_ge x (b : ℝ) with h | h
  · exact hab x hax h
  · exact hbc x h hxc

private theorem primeStep (p q k : ℕ)
    (h : 1 ≤ p ∧ p ≤ q ∧ 2 ^ k ≤ p ^ 4 ∧ 36 * (q - p) ^ 2 ≤ p * k ^ 2) (hq : q.Prime) :
    Cover p q := by
  rintro x hpx hxq
  refine ⟨q, hq, hxq, ?_⟩
  obtain ⟨hp, hpq, hpow, hgap⟩ := h
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hl : (k : ℝ) / 6 ≤ log x := by
    have hl' := log_le_log (by positivity : 0 < (2 : ℝ) ^ k)
      (show (2 : ℝ) ^ k ≤ (p : ℝ) ^ 4 by exact_mod_cast hpow)
    rw [log_pow, log_pow, Nat.cast_ofNat] at hl'
    have ht : (k : ℝ) * (2 / 3) ≤ k * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
    linarith [log_le_log (by linarith) hpx]
  have hd : (q : ℝ) - p ≤ √p * (k / 6 : ℝ) := by
    have hg : (36 : ℝ) * ((q - p : ℕ) : ℝ) ^ 2 ≤ p * (k : ℝ) ^ 2 := by
      exact_mod_cast hgap
    rw [Nat.cast_sub hpq] at hg
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith
  have he : √p * (k / 6 : ℝ) ≤ √x * log x :=
    mul_le_mul (sqrt_le_sqrt hpx) hl (by positivity) (sqrt_nonneg _)
  linarith

private theorem cover4 : Cover 4 53 := by
  refine (primeStep 4 5 8 (by decide) (by norm_num)).join ?_
  refine (primeStep 5 7 9 (by decide) (by norm_num)).join ?_
  refine (primeStep 7 11 11 (by decide) (by norm_num)).join ?_
  refine (primeStep 11 17 13 (by decide) (by norm_num)).join ?_
  refine (primeStep 17 23 16 (by decide) (by norm_num)).join ?_
  refine (primeStep 23 37 18 (by decide) (by norm_num)).join ?_
  exact primeStep 37 53 20 (by decide) (by norm_num)

private theorem cover53 : Cover 53 467 := by
  refine (primeStep 53 79 22 (by decide) (by norm_num)).join ?_
  refine (primeStep 79 113 25 (by decide) (by norm_num)).join ?_
  refine (primeStep 113 157 27 (by decide) (by norm_num)).join ?_
  refine (primeStep 157 211 29 (by decide) (by norm_num)).join ?_
  refine (primeStep 211 283 30 (by decide) (by norm_num)).join ?_
  refine (primeStep 283 367 32 (by decide) (by norm_num)).join ?_
  exact primeStep 367 467 34 (by decide) (by norm_num)

private theorem cover467 : Cover 467 1831 := by
  refine (primeStep 467 593 35 (by decide) (by norm_num)).join ?_
  refine (primeStep 593 739 36 (by decide) (by norm_num)).join ?_
  refine (primeStep 739 911 38 (by decide) (by norm_num)).join ?_
  refine (primeStep 911 1103 39 (by decide) (by norm_num)).join ?_
  refine (primeStep 1103 1321 40 (by decide) (by norm_num)).join ?_
  refine (primeStep 1321 1567 41 (by decide) (by norm_num)).join ?_
  exact primeStep 1567 1831 42 (by decide) (by norm_num)

private theorem cover1831 : Cover 1831 4643 := by
  refine (primeStep 1831 2137 43 (by decide) (by norm_num)).join ?_
  refine (primeStep 2137 2473 44 (by decide) (by norm_num)).join ?_
  refine (primeStep 2473 2843 45 (by decide) (by norm_num)).join ?_
  refine (primeStep 2843 3229 45 (by decide) (by norm_num)).join ?_
  refine (primeStep 3229 3659 46 (by decide) (by norm_num)).join ?_
  refine (primeStep 3659 4129 47 (by decide) (by norm_num)).join ?_
  exact primeStep 4129 4643 48 (by decide) (by norm_num)

private theorem cover4643 : Cover 4643 9257 := by
  refine (primeStep 4643 5179 48 (by decide) (by norm_num)).join ?_
  refine (primeStep 5179 5749 49 (by decide) (by norm_num)).join ?_
  refine (primeStep 5749 6367 49 (by decide) (by norm_num)).join ?_
  refine (primeStep 6367 7027 50 (by decide) (by norm_num)).join ?_
  refine (primeStep 7027 7727 51 (by decide) (by norm_num)).join ?_
  refine (primeStep 7727 8467 51 (by decide) (by norm_num)).join ?_
  exact primeStep 8467 9257 52 (by decide) (by norm_num)

private theorem cover9257 : Cover 9257 16033 := by
  refine (primeStep 9257 10079 52 (by decide) (by norm_num)).join ?_
  refine (primeStep 10079 10957 53 (by decide) (by norm_num)).join ?_
  refine (primeStep 10957 11867 53 (by decide) (by norm_num)).join ?_
  refine (primeStep 11867 12841 54 (by decide) (by norm_num)).join ?_
  refine (primeStep 12841 13859 54 (by decide) (by norm_num)).join ?_
  refine (primeStep 13859 14929 55 (by decide) (by norm_num)).join ?_
  exact primeStep 14929 16033 55 (by decide) (by norm_num)

private theorem cover16033 : Cover 16033 25253 := by
  refine (primeStep 16033 17191 55 (by decide) (by norm_num)).join ?_
  refine (primeStep 17191 18413 56 (by decide) (by norm_num)).join ?_
  refine (primeStep 18413 19661 56 (by decide) (by norm_num)).join ?_
  refine (primeStep 19661 20983 57 (by decide) (by norm_num)).join ?_
  refine (primeStep 20983 22349 57 (by decide) (by norm_num)).join ?_
  refine (primeStep 22349 23767 57 (by decide) (by norm_num)).join ?_
  exact primeStep 23767 25253 58 (by decide) (by norm_num)

private theorem cover25253 : Cover 25253 37123 := by
  refine (primeStep 25253 26783 58 (by decide) (by norm_num)).join ?_
  refine (primeStep 26783 28351 58 (by decide) (by norm_num)).join ?_
  refine (primeStep 28351 29989 59 (by decide) (by norm_num)).join ?_
  refine (primeStep 29989 31687 59 (by decide) (by norm_num)).join ?_
  refine (primeStep 31687 33427 59 (by decide) (by norm_num)).join ?_
  refine (primeStep 33427 35251 60 (by decide) (by norm_num)).join ?_
  exact primeStep 35251 37123 60 (by decide) (by norm_num)

private theorem cover37123 : Cover 37123 51893 := by
  refine (primeStep 37123 39047 60 (by decide) (by norm_num)).join ?_
  refine (primeStep 39047 41051 61 (by decide) (by norm_num)).join ?_
  refine (primeStep 41051 43103 61 (by decide) (by norm_num)).join ?_
  refine (primeStep 43103 45197 61 (by decide) (by norm_num)).join ?_
  refine (primeStep 45197 47353 61 (by decide) (by norm_num)).join ?_
  refine (primeStep 47353 49597 62 (by decide) (by norm_num)).join ?_
  exact primeStep 49597 51893 62 (by decide) (by norm_num)

private theorem cover51893 : Cover 51893 66889 := by
  refine (primeStep 51893 54217 62 (by decide) (by norm_num)).join ?_
  refine (primeStep 54217 56611 62 (by decide) (by norm_num)).join ?_
  refine (primeStep 56611 59107 63 (by decide) (by norm_num)).join ?_
  refine (primeStep 59107 61657 63 (by decide) (by norm_num)).join ?_
  refine (primeStep 61657 64237 63 (by decide) (by norm_num)).join ?_
  exact primeStep 64237 66889 63 (by decide) (by norm_num)

/-- A finite prime cover from four up to `2 ^ 16`. -/
theorem exists_prime_le_add_sqrt_mul_log_of_lt {x : ℝ} (hx : 4 ≤ x) (hx' : x < 65536) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + √x * log x := by
  suffices h : Cover 4 66889 from h x (by norm_num; exact hx) (by norm_num; linarith)
  refine cover4.join ?_
  refine cover53.join ?_
  refine cover467.join ?_
  refine cover1831.join ?_
  refine cover4643.join ?_
  refine cover9257.join ?_
  refine cover16033.join ?_
  refine cover25253.join ?_
  refine cover37123.join ?_
  exact cover51893

end TauCeti

end

/-!
## Prime gaps with an explicit coefficient of one

Under the Riemann hypothesis, `(x, x + √x log x]` contains a prime for
every real `x ≥ 4`. For `x ≥ 65536` this follows from the stronger counting
conclusion for that interval. A finite chain of primes covers the rest.

In the other direction, `(x - √x log x, x]` contains a prime for all `x ≥ 2`.
In particular this implies the respective bounds with coefficients `4 / π`
and `8 / 5` of Dudek and Ramaré–Saouter.

## References

* A. W. Dudek, *On the Riemann Hypothesis and the Difference Between Primes*,
  arXiv:1402.6417v2, Theorem 2.
-/

section

open Real Finset

namespace TauCeti

/-- A prime strictly above each real starting point from four onwards. -/
theorem exists_prime_le_add_sqrt_mul_log_of_riemannHypothesis (h : RiemannHypothesis)
    {x : ℝ} (hx : 4 ≤ x) : ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + √x * log x := by
  rcases lt_or_ge x 65536 with hlt | hge
  · exact exists_prime_le_add_sqrt_mul_log_of_lt hx hlt
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  have hc := sqrt_div_log_lt_primeCounting_sub_of_riemannHypothesis h hge
  rw [Chebyshev.primeCounting_sub_eq_card_filter_Ioc
    (le_add_of_nonneg_right (by positivity))] at hc
  have hn := Nat.cast_pos.mp ((by positivity : 0 < √x / log x).trans hc)
  obtain ⟨q, hq⟩ := card_pos.mp hn
  obtain ⟨hm, hp⟩ := mem_filter.mp hq
  obtain ⟨hlq, hqu⟩ := mem_Ioc.mp hm
  exact ⟨q, hp, (Nat.floor_lt hx₀.le).mp hlq, (Nat.le_floor_iff (by positivity)).mp hqu⟩

/-- The next prime after any prime greater than three is at distance
at most the square root of the smaller prime times its natural logarithm. -/
theorem primeGap_le_sqrt_mul_log_of_riemannHypothesis (h : RiemannHypothesis)
    (n : ℕ) (hp : 3 < Nat.nth Nat.Prime n) :
    let p : ℝ := Nat.nth Nat.Prime n
    (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ √p * log p := by
  let p := Nat.nth Nat.Prime n
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p from hp)
  obtain ⟨q, hq, hpq, hd⟩ := exists_prime_le_add_sqrt_mul_log_of_riemannHypothesis h hp'
  have hc : n + 1 ≤ Nat.count Nat.Prime q :=
    (Nat.primeCounting_nth_prime n).ge.trans
      (Nat.count_monotone _ (Nat.succ_le_of_lt (by exact_mod_cast hpq : p < q)))
  have hnext := (Nat.nth_monotone Nat.infinite_setOfPred_prime hc).trans_eq (Nat.nth_count hq)
  exact sub_le_iff_le_add'.mpr ((Nat.cast_le.mpr hnext).trans hd)

private theorem exists_prime_below_of_lt_five {x : ℝ} (hx : 2 ≤ x) (hx' : x < 5) :
    ∃ p : ℕ, p.Prime ∧ x - √x * log x < p ∧ (p : ℝ) ≤ x := by
  rcases lt_or_ge x 3 with h | h
  · refine ⟨2, Nat.prime_two, ?_, by simpa⟩
    have hl : 2 / 3 ≤ log x := by linarith [log_two_gt_d9, log_le_log (by norm_num) hx]
    have hd : 3 / 2 * (x - 2) < √x := lt_sqrt_of_sq_lt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le)])
    norm_num
    linarith [mul_le_mul_of_nonneg_left hl (sqrt_nonneg x)]
  · refine ⟨3, Nat.prime_three, ?_, by simpa⟩
    have hl : 1 ≤ log x := by
      have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3)
        (show (2 : ℝ) ^ 3 ≤ x ^ 2 by nlinarith)
      rw [log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at ht
      linarith [log_two_gt_d9]
    have hd : x - 3 < √x := lt_sqrt_of_sq_lt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx'.le)])
    norm_num
    linarith [le_mul_of_one_le_right (sqrt_nonneg x) hl]

/-- The backwards interval of the same width works starting at two. -/
theorem exists_prime_gt_sub_sqrt_mul_log_of_riemannHypothesis (h : RiemannHypothesis)
    {x : ℝ} (hx : 2 ≤ x) : ∃ p : ℕ, p.Prime ∧ x - √x * log x < p ∧ (p : ℝ) ≤ x := by
  rcases lt_or_ge x 5 with hlt | hge
  · exact exists_prime_below_of_lt_five hx hlt
  refine (Nat.exists_primes_of_nth_prime_gap_le (b := 5) (x := x) (M := √x * log x)
    ⟨5, Nat.prime_five, by norm_num, by simpa⟩ ?_).1
  intro n hn hnx
  have hp : 3 < Nat.nth Nat.Prime n := by
    exact_mod_cast (show 3 < (Nat.nth Nat.Prime n : ℝ) by linarith)
  refine (primeGap_le_sqrt_mul_log_of_riemannHypothesis h n hp).trans ?_
  have h₀ : 0 < (Nat.nth Nat.Prime n : ℝ) := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ (Nat.nth Nat.Prime n : ℝ))
  exact mul_le_mul (sqrt_le_sqrt hnx) (log_le_log h₀ hnx) hl (sqrt_nonneg _)

/-- **Dudek's theorem** on primes in short intervals under RH. -/
theorem dudek_of_riemannHypothesis (h : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - 4 / π * √x * log x < p ∧ (p : ℝ) ≤ x := by
  obtain ⟨p, hp, h₁, h₂⟩ := exists_prime_gt_sub_sqrt_mul_log_of_riemannHypothesis h hx
  refine ⟨p, hp, lt_of_le_of_lt (sub_le_sub_left ?_ _) h₁, h₂⟩
  refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sqrt_nonneg _) ?_)
    (log_nonneg (by linarith))
  rw [le_div_iff₀ pi_pos]
  linarith [pi_lt_four]

/-- The Ramaré–Saouter constant follows by enlarging Dudek's interval. -/
theorem ramare_saouter_of_riemannHypothesis (h : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - 8 / 5 * √x * log x < p ∧ (p : ℝ) ≤ x := by
  obtain ⟨p, hp, h₁, h₂⟩ := dudek_of_riemannHypothesis h hx
  refine ⟨p, hp, lt_of_le_of_lt (sub_le_sub_left ?_ _) h₁, h₂⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    (log_nonneg (by linarith))
  rw [div_le_iff₀ pi_pos]
  linarith [pi_gt_three]

end TauCeti

end

/-! ## Deductions from the community theorem -/

open Real

/-- More than `√x / log x` primes in a specified short interval. -/
theorem primesInShortInterval {x : ℝ} (hx : 65536 ≤ x) :
    √x / log x < (Nat.primeCounting ⌊x + √x * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ :=
  TauCeti.sqrt_div_log_lt_primeCounting_sub_of_riemannHypothesis riemannHypothesis hx

/-- Starting at four, the next prime is at distance at most `√x log x`. -/
theorem primeAbove {x : ℝ} (hx : 4 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + √x * log x :=
  TauCeti.exists_prime_le_add_sqrt_mul_log_of_riemannHypothesis riemannHypothesis hx

/-- The gap after each prime greater than three. -/
theorem primeGap (n : ℕ) (hp : 3 < Nat.nth Nat.Prime n) :
    let p : ℝ := Nat.nth Nat.Prime n
    (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ √p * log p :=
  TauCeti.primeGap_le_sqrt_mul_log_of_riemannHypothesis riemannHypothesis n hp

/-- In the other direction, the bound holds from two. -/
theorem primeBelow {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - √x * log x < p ∧ (p : ℝ) ≤ x :=
  TauCeti.exists_prime_gt_sub_sqrt_mul_log_of_riemannHypothesis riemannHypothesis hx

/-- Dudek's explicit inequality with coefficient `4 / π`. -/
theorem dudek {x : ℝ} (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - 4 / π * √x * log x < p ∧ (p : ℝ) ≤ x :=
  TauCeti.dudek_of_riemannHypothesis riemannHypothesis hx
