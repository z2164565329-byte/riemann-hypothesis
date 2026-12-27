/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Bridge.Analysis.Complex.Hadamard.Riesz
public import Bridge.NumberTheory.LFunctions.Zeros.Counting.Dirichlet
public import Bridge.NumberTheory.LSeries.RiemannZeta.FirstRieszSum
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
public import TauCeti.NumberTheory.Chebyshev.Basic
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
public import TauCeti.NumberTheory.PrimeCounting
import Bridge.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import Bridge.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import Bridge.NumberTheory.LFunctions.Zeros.Counting.CappedReciprocal
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Main

/-!
# Cramér's theorem from the Lean proof of RH

The last three declarations use the Lean community edition of Levent Alpöge's proof
with Claude. They have no RH assumption. This file assembles the six modules of
TauCetiProject/TauCeti#72844 by z2164565329-byte with OpenAI Codex. It also includes
two Chebyshev inequalities from Tau Ceti at 0866f4ca, missing at the original RH pin.

See VERIFY-CRAMER.md for the precise upstream revisions and reproduction steps.
-/

public section

/-!
## An inverse square weight for zeros in height bands

A bound of order `log (N (|t| + 2))` per unit band gives a bound of order
`(1 + log (N T)) / T` after weighting by `(T + |Im ρ|)⁻²`. This is useful for
a second difference of the Riesz sum. It saves one logarithm over estimating
two first differences separately.

We majorize the sum of band weights by differences of `(1 + log (N x)) / x`.
This treats the low zeros and the tail together and works for any finite set.
-/

section

open Finset Complex
open scoped Nat

namespace Real

private theorem log_div_sq_le_two_mul_sub {x N : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) :
    log (N * x) / x ^ 2 ≤
      2 * ((1 + log (N * x)) / x - (1 + log (N * (x + 1))) / (x + 1)) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hN₀ := zero_lt_one.trans_le hN
  have hlog : 0 ≤ log (N * x) := log_nonneg (one_le_mul_of_one_le_of_one_le hN hx)
  have hd : (log (N * (x + 1)) - log (N * x)) * x ≤ 1 := by
    rw [log_mul hN₀.ne' (by positivity), log_mul hN₀.ne' hx₀.ne', add_sub_add_left_eq_sub]
    simpa using (le_div_iff₀ hx₀).mp (log_sub_log_le_sub_div hx₀ (by positivity : 0 < x + 1))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hd hx₀.le, mul_le_mul_of_nonneg_right hx hlog]

/-- A uniform bound for partial sums of the inverse square weight with a logarithmic
factor. The shift by `T` makes the estimate useful even when `k = 0`. -/
theorem sum_range_log_div_add_sq_le {T N : ℝ} (hT : 2 ≤ T) (hN : 1 ≤ N) (n : ℕ) :
    ∑ k ∈ range n, log (N * (k + 2 : ℝ)) / (T + k) ^ 2 ≤
      2 * ((1 + log (N * T)) / T) := by
  let f (k : ℕ) := (1 + log (N * (T + k))) / (T + k)
  have hN₀ := zero_lt_one.trans_le hN
  have _hT₀ := two_pos.trans_le hT
  have hf (k : ℕ) : 0 ≤ f k := by
    have := log_nonneg (one_le_mul_of_one_le_of_one_le hN (by linarith : 1 ≤ T + k))
    unfold f
    positivity
  calc
    _ ≤ ∑ k ∈ range n, 2 * (f k - f (k + 1)) := by
      refine sum_le_sum fun k _ ↦ ?_
      have h := log_div_sq_le_two_mul_sub (by linarith : 1 ≤ T + k) hN
      simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
      refine le_trans ?_ h
      exact div_le_div_of_nonneg_right (log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hN₀.le)) (by positivity)
    _ = 2 * (f 0 - f n) := by rw [← mul_sum, sum_range_sub']
    _ ≤ _ := by simpa [f] using mul_le_mul_of_nonneg_left (sub_le_self (f 0) (hf n)) two_pos.le

end Real

namespace TauCeti

/-- A logarithmic mass bound per unit band controls the total mass weighted by
the inverse square of shifted absolute height. -/
theorem sum_div_add_abs_im_sq_le_of_band_le (m : ℂ → ℝ) {S : Finset ℂ} {T N B : ℝ}
    (hT : 2 ≤ T) (hN : 1 ≤ N) (hB : 0 ≤ B) (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hband : ∀ (t : ℝ) (V : Finset ℂ), V ⊆ S → (∀ ρ ∈ V, |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ V, m ρ ≤ B * Real.log (N * (|t| + 2))) :
    ∑ ρ ∈ S, m ρ / (T + |ρ.im|) ^ 2 ≤ 4 * B * ((1 + Real.log (N * T)) / T) := by
  let k (ρ : ℂ) := ⌊|ρ.im|⌋₊
  let n := S.sup k + 1
  have _hT₀ := two_pos.trans_le hT
  have hk : ∀ ρ ∈ S, k ρ ∈ range n :=
    fun ρ hρ ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup hρ))
  have hc (j : ℕ) : ∑ ρ ∈ S with k ρ = j, m ρ ≤ 2 * B * Real.log (N * (j + 2 : ℝ)) := by
    rw [two_mul, add_mul]
    apply sum_filter_floor_abs_im_eq_le_of_band_le (B := fun _ ↦ B * Real.log (N * (j + 2 : ℝ)))
    intro t ht V hV h
    simpa only [ht] using hband t V hV h
  calc
    _ ≤ ∑ ρ ∈ S, m ρ / (T + k ρ) ^ 2 := by
      refine sum_le_sum fun ρ hρ ↦ ?_
      exact div_le_div_of_nonneg_left (hm ρ hρ) (by positivity)
        (by gcongr; exact Nat.floor_le (abs_nonneg _))
    _ = ∑ j ∈ range n, ∑ ρ ∈ S with k ρ = j, m ρ / (T + k ρ) ^ 2 :=
      (sum_fiberwise_of_maps_to hk _).symm
    _ ≤ ∑ j ∈ range n, 2 * B * (Real.log (N * (j + 2 : ℝ)) / (T + j) ^ 2) := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [← mul_div_assoc]
      refine le_trans ?_ (div_le_div_of_nonneg_right (hc j) (by positivity : 0 ≤ (T + j) ^ 2))
      rw [sum_div]
      exact sum_le_sum fun ρ hρ ↦ by rw [(mem_filter.mp hρ).2]
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (Real.sum_range_log_div_add_sq_le hT hN n)
        (by positivity : 0 ≤ 2 * B)).trans_eq (by ring)

/-- Inverse square weights at scale `T` for the zeros of a primitive Dirichlet L-function.
The constant is uniform in the character, its conductor and the finite subset of the strip. -/
theorem exists_sum_analyticOrderNatAt_LFunction_div_add_abs_im_sq_le :
    ∃ C > (0 : ℝ), ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ {T : ℝ}, 2 ≤ T → ∀ (S : Finset ℂ), (∀ ρ ∈ S, ρ.re ∈ Set.Icc 0 1) →
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) / (T + |ρ.im|) ^ 2 ≤
          C * ((1 + Real.log (N * T)) / T) := by
  obtain ⟨A, hA, ha⟩ := exists_sum_analyticOrderNatAt_LFunction_le_mul_log
  refine ⟨4 * A, by positivity, fun {N} _ χ hχ {T} hT S hS ↦ ?_⟩
  refine sum_div_add_abs_im_sq_le_of_band_le _ hT (Nat.one_le_cast.mpr NeZero.one_le)
    hA.le (fun _ _ ↦ Nat.cast_nonneg _) fun t V hV h ↦ ?_
  exact ha χ hχ t V fun ρ hρ ↦ ⟨hS ρ (hV hρ), h ρ hρ⟩

end TauCeti

end

/-!
## A geometric second difference of the first Riesz zero series

At the points `x, xr, xr²` the coefficients `r, -(1 + r), 1` annihilate every
affine function. On a complex power they give the factor
`(r^ρ - 1) (r^ρ - r)`. Dividing by the two denominators of the Riesz kernel
leaves two factors bounded by `4 / (T + |Im ρ|)`, up to a factor `r ≤ 2`,
where `r - 1 ≤ 1 / T`. In particular, there is no singular weight at low zeros.

For the additive second difference method in the study of prime gaps, see
A. Dudek, *On the Riemann hypothesis and the difference between primes*, §2.
-/

section

open Complex Filter Set

namespace Complex

/-- The divided difference of a power on a short multiplicative interval.
The real-part restriction controls low frequencies and the denominator
supplies the decay at high frequencies. -/
theorem norm_cpow_sub_one_div_le_of_mul_sub_le_one {r T : ℝ} {z : ℂ}
    (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T) (hstep : T * (r - 1) ≤ 1)
    (hz : z.re ≤ 1) :
    ‖((r : ℂ) ^ z - 1) / z‖ ≤ 4 / (T + |z.im|) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hnear : ‖((r : ℂ) ^ z - 1) / z‖ ≤ r - 1 := by
    simpa using norm_sub_cpow_div_le_sub_rpow_div (a := 1) le_rfl hr one_ne_zero hz
  have hfar : ‖(r : ℂ) ^ z - 1‖ ≤ 3 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one, norm_cpow_eq_rpow_re_of_pos hr₀]
    have h := Real.rpow_le_rpow_of_exponent_le hr hz
    rw [Real.rpow_one] at h
    linarith
  apply (le_div_iff₀ (by positivity : 0 < T + |z.im|)).2
  rw [mul_add]
  have hl := (mul_le_mul_of_nonneg_right hnear hT.le).trans ((mul_comm _ _).le.trans hstep)
  have hh : ‖((r : ℂ) ^ z - 1) / z‖ * |z.im| ≤ 3 := by
    refine (mul_le_mul_of_nonneg_left (abs_im_le_norm z) (norm_nonneg _)).trans ?_
    rcases eq_or_ne z 0 with rfl | hn
    · simp
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    exact hfar
  linarith

end Complex

namespace TauCeti

-- Factor before taking norms, so each difference compensates one denominator.
private theorem riesz_geometric_factorization {x r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (z : ℂ) (m : ℕ) :
    let g (y : ℝ) := (m : ℂ) / (z * (1 - z)) * (y : ℂ) ^ z
    g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x =
      -(m : ℂ) * (x : ℂ) ^ z * r * (((r : ℂ) ^ z - 1) / z) *
        (((r : ℂ) ^ (z - 1) - 1) / (z - 1)) := by
  intro g
  have he : (r : ℂ) * ((r : ℂ) ^ (z - 1) - 1) = (r : ℂ) ^ z - r := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr hr.ne'), cpow_one, mul_sub, mul_div_cancel₀ _
      (ofReal_ne_zero.mpr hr.ne'), mul_one]
  unfold g
  rw [ofReal_mul (x * r) r, ofReal_mul_cpow (mul_pos hx hr).le, ofReal_mul x r,
    ofReal_mul_cpow hx.le]
  rw [show 1 - z = -(z - 1) by ring, mul_neg, div_neg, div_eq_mul_inv, mul_inv]
  simp only [div_eq_mul_inv]
  linear_combination (m : ℂ) * (x : ℂ) ^ z * ((r : ℂ) ^ z - 1) * z⁻¹ * (z - 1)⁻¹ * he

private theorem norm_riesz_geometric_term_le {x r σ T : ℝ} {z : ℂ} (m : ℕ)
    (hx : 1 ≤ x) (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T)
    (hstep : T * (r - 1) ≤ 1) (hz : z.re ≤ 1) (hs : z.re ≤ σ) :
    let g (y : ℝ) := (m : ℂ) / (z * (1 - z)) * (y : ℂ) ^ z
    ‖g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x‖ ≤
      32 * x ^ σ * (m / (T + |z.im|) ^ 2) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hr₀ := zero_lt_one.trans_le hr
  have h₁ := norm_cpow_sub_one_div_le_of_mul_sub_le_one hr hr₂ hT hstep hz
  have h₂ := norm_cpow_sub_one_div_le_of_mul_sub_le_one (z := z - 1) hr hr₂ hT hstep
    (by rw [sub_re, one_re]; linarith)
  rw [sub_im, one_im, sub_zero] at h₂
  intro g
  rw [riesz_geometric_factorization hx₀ hr₀ z m]
  simp only [norm_mul, norm_neg, norm_natCast, norm_cpow_eq_rpow_re_of_pos hx₀,
    norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
  calc
    _ ≤ m * x ^ σ * 2 * (4 / (T + |z.im|)) * (4 / (T + |z.im|)) := by
      gcongr
    _ = _ := by rw [sq (T + |z.im|), div_mul_eq_div_div]; ring

/-- If the zeros up to any finite cutoff have total inverse square weight at most
`B` at scale `T`, a geometric second difference at relative step at most `1 / T`
costs at most `32 x^σ B`. The real parts of the zeros are bounded by both `σ` and one. -/
theorem OrderLE.norm_rieszZeroSeries_geometric_sub_le {f : ℂ → ℂ} {A σ : ℝ}
    (ho : OrderLE f A) (hA : A < 2) (hf : Differentiable ℂ f)
    (h₁ : ∀ z, f z = 0 → z.re ≤ 1) (hσ : ∀ z, f z = 0 → z.re ≤ σ)
    {x r T B : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T)
    (hstep : T * (r - 1) ≤ 1)
    (hB : ∀ S : Finset ℂ, (∀ z ∈ S, f z = 0) →
      ∑ z ∈ S, ((MeromorphicOn.divisor f univ z).toNat : ℝ) / (T + |z.im|) ^ 2 ≤ B) :
    ‖rieszZeroSeries f (x * r * r) - (1 + r : ℂ) * rieszZeroSeries f (x * r) +
      (r : ℂ) * rieszZeroSeries f x‖ ≤ 32 * x ^ σ * B := by
  classical
  have _hx₀ := zero_lt_one.trans_le hx
  have hxr := one_le_mul_of_one_le_of_one_le hx hr
  have hs (y : ℝ) (hy : 1 ≤ y) := (ho.summable_norm_rieszZeroSeries hf hA h₁ hy).of_norm.hasSum
  have hsum := ((hs (x * r * r) (one_le_mul_of_one_le_of_one_le hxr hr)).sub
    ((hs (x * r) hxr).mul_left (1 + r : ℂ))).add ((hs x hx).mul_left (r : ℂ))
  simp only [rieszZeroSeries_def]
  refine le_of_tendsto hsum.norm (Eventually.of_forall fun s ↦ ?_)
  have h := hB (s.image Subtype.val) (by
    intro z hz
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop)
  rw [Finset.sum_image (fun _ _ _ _ he ↦ Subtype.ext he)] at h
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32 * x ^ σ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hz := (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero z.prop
  exact norm_riesz_geometric_term_le _ hx hr hr₂ hT hstep (h₁ _ hz) (hσ _ hz)

end TauCeti

end

/-!
## Geometric windows for first Riesz sums

A combination of three Riesz sums with endpoints `x, xr, xr²` has a nonnegative
tent weight supported in `(x,xr²)`. The peak of the tent is `r - 1` at `xr`.
This controls the combination by the sharp sum of the norms of the coefficients
in that interval, without a rounding error at either endpoint.
-/

section

open Finset

namespace TauCeti

/-- On the normalized coordinate `u = x / n`, the combination of ramps vanishes
for `u ≥ 1`, and otherwise lies between zero and `r - 1`. -/
theorem geometric_ramp_mem_Icc {r : ℝ} (hr : 1 ≤ r) (u : ℝ) :
    max (u * r * r - 1) 0 - (1 + r) * max (u * r - 1) 0 + r * max (u - 1) 0 ∈
      Set.Icc 0 (if 1 ≤ u then 0 else r - 1) := by
  have hr₀ := zero_le_one.trans hr
  by_cases hu : 1 ≤ u
  · have hur := one_le_mul_of_one_le_of_one_le hu hr
    rw [ite_eq_left hu, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hur),
      max_eq_left (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hur hr))]
    exact Set.mem_Icc.mpr (le_antisymm_iff.mp (show (0 : ℝ) = _ by ring))
  rw [ite_eq_right hu, max_eq_right (sub_nonpos.mpr (le_of_not_ge hu)), mul_zero, add_zero]
  rcases le_total 1 (u * r) with hur | hur
  · rw [max_eq_left (sub_nonneg.mpr hur),
      max_eq_left (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hur hr))]
    have h := mul_le_mul_of_nonneg_right (le_of_not_ge hu) hr₀
    constructor <;> linarith
  · rw [max_eq_right (sub_nonpos.mpr hur), mul_zero, sub_zero]
    refine ⟨le_max_right .., max_le ?_ (sub_nonneg.mpr hr)⟩
    linarith [mul_le_mul_of_nonneg_right hur hr₀]

private theorem abs_geometric_ramp_le {x r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n) :
    |max (x * r * r / n - 1) 0 - (1 + r) * max (x * r / n - 1) 0 +
      r * max (x / n - 1) 0| ≤ if n ≤ ⌊x⌋₊ then 0 else r - 1 := by
  have h := geometric_ramp_mem_Icc hr (x / n)
  simp only [div_mul_eq_mul_div, one_le_div (Nat.cast_pos.mpr hn),
    ← Nat.le_floor_iff' hn.ne'] at h
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The geometric second difference of the first Riesz sum is bounded by `r - 1`
times the sum of coefficient norms in the window. The coefficients may be complex. -/
theorem norm_rieszSum_geometric_sub_le (a : ℕ → ℂ) {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    ‖rieszSum a (x * r * r) - (1 + r : ℂ) * rieszSum a (x * r) + (r : ℂ) * rieszSum a x‖ ≤
      (r - 1) * ∑ n ∈ Ioc ⌊x⌋₊ ⌊x * r * r⌋₊, ‖a n‖ := by
  have h₁ := le_mul_of_one_le_right hx hr
  have h₂ := le_mul_of_one_le_right (hx.trans h₁) hr
  let N := ⌊x * r * r⌋₊
  rw [rieszSum_eq_sum_max_of_floor_le a (le_refl N),
    rieszSum_eq_sum_max_of_floor_le a (Nat.floor_mono h₂),
    rieszSum_eq_sum_max_of_floor_le a (Nat.floor_mono (h₁.trans h₂)), mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖a n‖ * (if n ≤ ⌊x⌋₊ then 0 else r - 1) := by
      refine sum_le_sum fun n hn ↦ ?_
      have hw := abs_geometric_ramp_le (x := x) hr (mem_Icc.mp hn).1
      rw [mul_left_comm (1 + r : ℂ), mul_left_comm (r : ℂ), ← mul_sub, ← mul_add, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs]
      exact hw
    _ = _ := by
      have hs : (Icc 1 N).filter (fun n ↦ ¬ n ≤ ⌊x⌋₊) = Ioc ⌊x⌋₊ N := by
        ext n
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
      rw [show Ioc ⌊x⌋₊ ⌊x * r * r⌋₊ = _ from hs.symm, sum_filter, mul_sum]
      exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp_all [mul_comm]

end TauCeti

end

/-!
## Zeta zeros in a geometric Riesz window

A zero-free region to the right of `σ` gives an error of order `x^σ (1 + log T) / T`
in the geometric second difference of the zero sum, for a relative step at most
`1 / T`. The contribution from the origin cancels and the gamma terms are bounded.
-/

section

open Complex

namespace TauCeti

open LFunctions

/-- A bound uniform in the window, cutoff and zero-free exponent. -/
theorem exists_norm_rieszZeroSeries_zeta_geometric_sub_le :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, ZeroFreeRightOf σ riemannZeta →
      ∀ {x r T : ℝ}, 1 ≤ x → 1 ≤ r → r ≤ 2 → 2 ≤ T → T * (r - 1) ≤ 1 →
        let Z := rieszZeroSeries zetaEntireCompletion
        ‖Z (x * r * r) - (1 + r : ℂ) * Z (x * r) + (r : ℂ) * Z x‖ ≤
          C * x ^ σ * ((1 + Real.log T) / T) := by
  obtain ⟨A, hA, hcount⟩ := exists_sum_analyticOrderNatAt_LFunction_div_add_abs_im_sq_le
  refine ⟨32 * A, by positivity, fun {σ} hσ {x r T} hx hr hr₂ hT hstep ↦ ?_⟩
  intro Z
  have hz (ρ : ℂ) (hρ : zetaEntireCompletion ρ = 0) : ρ.re ≤ σ := by
    have hm := zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hρ
    exact le_of_not_gt fun h ↦ zeroFreeRightOf_riemannZeta_iff.mp hσ ρ h
      (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hm).1
  rw [show 32 * A * x ^ σ * ((1 + Real.log T) / T) =
      32 * x ^ σ * (A * ((1 + Real.log T) / T)) by ring]
  refine orderLE_zetaEntireCompletion.norm_rieszZeroSeries_geometric_sub_le (by norm_num)
    differentiable_zetaEntireCompletion
    (fun ρ hρ ↦ (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ).2.le) hz hx hr hr₂
    (two_pos.trans_le hT) hstep fun S hS ↦ ?_
  have hc := hcount (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    hT S (fun ρ hρ ↦ Set.Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero (hS ρ hρ)))
  rw [DirichletCharacter.LFunction_modOne_eq] at hc
  simp only [Nat.cast_one, one_mul] at hc
  refine le_trans (Finset.sum_le_sum fun ρ hρ ↦ le_of_eq ?_) hc
  rw [← zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion,
    zetaZeroMult_eq_analyticOrderNatAt_riemannZeta
      (Gammaℝ_ne_zero_of_re_pos (re_mem_Ioo_of_zetaEntireCompletion_eq_zero (hS ρ hρ)).1)]

namespace PrimitiveDirichletCharacter

-- The origin contributes a constant and vanishes in this combination.
private theorem exists_norm_geometric_correction_le :
    ∃ B ≥ (0 : ℝ), ∀ {x r : ℝ}, 1 ≤ x → 1 ≤ r → r ≤ 2 →
      let G := rieszGammaCorrection 2 2
      ‖G (x * r * r) - (1 + r : ℂ) * G (x * r) + (r : ℂ) * G x‖ ≤ B := by
  obtain ⟨D, hD⟩ := exists_norm_rieszGammaCorrection_le (a := 2) (d := 2)
    (by norm_num) (by norm_num)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (by simpa using hD 1 le_rfl)
  have hg (y : ℝ) (hy : 1 ≤ y) : ‖rieszGammaCorrection 2 2 y‖ ≤ D := by
    exact (hD y hy).trans (mul_le_of_le_one_right hD₀ (Real.rpow_le_one_of_one_le_of_nonpos
      hy (by norm_num)))
  refine ⟨6 * D, by positivity, fun {x r} hx hr hr₂ ↦ ?_⟩
  intro G
  have hxr := one_le_mul_of_one_le_of_one_le hx hr
  have hr₀ := zero_le_one.trans hr
  refine (norm_add_le ..).trans ((add_le_add_left (norm_sub_le ..) _).trans ?_)
  rw [norm_mul, norm_mul, ← ofReal_one, ← ofReal_add, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr₀, abs_of_nonneg (by linarith : 0 ≤ 1 + r)]
  calc
    _ ≤ D + (1 + 2) * D + 2 * D := by
      exact add_le_add (add_le_add (hg _ (one_le_mul_of_one_le_of_one_le hxr hr))
        (mul_le_mul (by linarith) (hg _ hxr) (norm_nonneg _) (by norm_num)))
        (mul_le_mul hr₂ (hg _ hx) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The geometric window of the conductor-one remainder is bounded by the
weighted zero estimate and an absolute constant. -/
theorem exists_norm_rieszRemainder_one_geometric_sub_le :
    ∃ C > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ {σ : ℝ}, ZeroFreeRightOf σ riemannZeta →
      ∀ {x r T : ℝ}, 1 ≤ x → 1 ≤ r → r ≤ 2 → 2 ≤ T → T * (r - 1) ≤ 1 →
        let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
        ‖R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x‖ ≤
          C * x ^ σ * ((1 + Real.log T) / T) + B := by
  obtain ⟨C, hC, hZ⟩ := exists_norm_rieszZeroSeries_zeta_geometric_sub_le
  obtain ⟨B, hB, hG⟩ := exists_norm_geometric_correction_le
  refine ⟨C, hC, B, hB, fun {σ} hσ {x r T} hx hr hr₂ hT hstep ↦ ?_⟩
  intro R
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
  exact (norm_add_le ..).trans (add_le_add (hZ hσ hx hr hr₂ hT hstep) (hG hx hr hr₂))

end PrimitiveDirichletCharacter

end TauCeti

end

/-!
## From a short geometric window for ψ to a short interval for primes

An estimate for the increase of `ψ` with an error of size `x^σ log x` gives more than
`x^σ` primes in an interval of length `C x^σ log x`. We charge prime powers with
exponent at least two at the upper endpoint only. One fixed interval then covers all
the small starting points, so the conclusion holds from `x = 2`.
-/

section

open Filter Finset Real
open scoped Chebyshev

namespace Nat

/-- A gap bound for consecutive primes starting between `b` and `x` gives primes on
both sides of `x`, with the same bound. It suffices to know a single prime in `[b,x]`
to start the argument. If `x` is prime, it is the left neighbor. -/
theorem exists_primes_of_nth_prime_gap_le {b x M : ℝ}
    (hstart : ∃ r : ℕ, r.Prime ∧ b ≤ r ∧ (r : ℝ) ≤ x)
    (hgap : ∀ n : ℕ, b ≤ (nth Prime n : ℝ) → (nth Prime n : ℝ) ≤ x →
      (nth Prime (n + 1) : ℝ) - nth Prime n ≤ M) :
    (∃ p : ℕ, p.Prime ∧ x - M < p ∧ (p : ℝ) ≤ x) ∧
    (∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + M) := by
  obtain ⟨r, hr, hbr, hrx⟩ := hstart
  have hi := nth_count hr
  have hrπ := monotone_primeCounting (le_floor hrx)
  rw [← hi, primeCounting_nth_prime] at hrπ
  obtain ⟨n, hn⟩ := exists_eq_succ_of_ne_zero (show primeCounting ⌊x⌋₊ ≠ 0 by omega)
  rw [hn] at hrπ
  have hp : b ≤ (nth Prime n : ℝ) := by
    refine hbr.trans (cast_le.mpr ?_)
    exact hi.ge.trans (nth_monotone infinite_setOfPred_prime (by omega))
  have hpx : (nth Prime n : ℝ) ≤ x := by
    refine (le_floor_iff' (prime_nth_prime n).ne_zero).mp ?_
    exact le_of_lt_succ (nth_lt_of_lt_count (p := Prime)
      (show n < primeCounting ⌊x⌋₊ by omega))
  have hxq : x < (nth Prime (n + 1) : ℝ) := by
    have hq := le_nth_count infinite_setOfPred_prime (⌊x⌋₊ + 1)
    change ⌊x⌋₊ + 1 ≤ nth Prime (primeCounting ⌊x⌋₊) at hq
    rw [hn] at hq
    exact (lt_floor_add_one x).trans_le (by exact_mod_cast hq)
  have h := hgap n hp hpx
  exact ⟨⟨_, prime_nth_prime n, by linarith, hpx⟩, ⟨_, prime_nth_prime (n + 1), hxq, by linarith⟩⟩

end Nat

namespace Chebyshev

theorem theta_sub_theta_le_card_mul_log {y x B : ℝ} (hxB : x ≤ B) :
    θ x - θ y ≤ #((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime) * log B := by
  rcases le_total y x with hyx | hxy
  · rw [theta_sub_theta_eq_sum_Ioc hyx, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
    obtain ⟨hp, hpp⟩ := mem_filter.mp hp
    exact log_le_log (mod_cast hpp.pos)
      (((Nat.le_floor_iff' hpp.ne_zero).mp (mem_Ioc.mp hp).2).trans hxB)
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono hxy), filter_empty, card_empty, Nat.cast_zero,
      zero_mul, sub_nonpos]
    exact theta_mono hxy

/-- For `x ≤ B` and `1 < B`, the number of primes `y < p ≤ x` is at least
`(θ(x) - θ(y)) / log B`. -/
theorem theta_sub_theta_div_log_le_card {y x B : ℝ} (hxB : x ≤ B) (hB : 1 < B) :
    (θ x - θ y) / log B ≤ #((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime) :=
  (div_le_iff₀ (log_pos hB)).mpr (theta_sub_theta_le_card_mul_log hxB)

/-- The prime count in a real interval, with the left endpoint excluded. -/
theorem primeCounting_sub_eq_card_filter_Ioc {x y : ℝ} (hxy : x ≤ y) :
    (Nat.primeCounting ⌊y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ =
      #((Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
  rw [Nat.cast_primeCounting_eq_sum_Ioc_ite, Nat.cast_primeCounting_eq_sum_Ioc_ite,
    ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hxy), add_sub_cancel_left,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- Extend a lower bound valid for large starting points to all `x ≥ 2` by enlarging
the constant. The interval starting at the threshold works for smaller `x`. -/
private theorem extend_primeCounting_lower {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 0 < K)
    (h : ∀ᶠ x : ℝ in atTop, x ^ σ <
      (Nat.primeCounting ⌊x + K * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → x ^ σ <
      (Nat.primeCounting ⌊x + C * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  let B := X + K * X ^ σ * log X
  let C := max K (B / log 2)
  have hC : 0 < C := hK.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx₁ : 1 < x := by linarith
  have hl := log_pos hx₁
  have hp : 0 < x := by linarith
  rcases le_total X x with h₁ | h₁
  · refine (hX x h₁).trans_le (sub_le_sub_right ?_ _)
    refine Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono ?_))
    have : K ≤ C := le_max_left _ _
    gcongr
  · have hB : B ≤ x + C * x ^ σ * log x := by
      calc
        B ≤ C * log 2 := (div_le_iff₀ (by positivity : 0 < log 2)).mp (le_max_right _ _)
        _ ≤ C * x ^ σ * log x := by
          gcongr
          exact le_mul_of_one_le_right hC.le (one_le_rpow hx₁.le hσ)
        _ ≤ _ := le_add_of_nonneg_left hp.le
    refine (rpow_le_rpow hp.le h₁ hσ).trans_lt ((hX X le_rfl).trans_le ?_)
    exact sub_le_sub (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hB)))
      (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h₁)))

private theorem eventually_short_step {σ K : ℝ} (hσ : σ < 1) :
    ∀ᶠ x : ℝ in atTop, K * x ^ σ * log x / x ≤ 1 / 2 := by
  have ht := (isLittleO_log_rpow_atTop (sub_pos.mpr hσ)).tendsto_div_nhds_zero
  have ht' := (ht.const_mul K).eventually (gt_mem_nhds
    (by simp : K * 0 < (1 / 2 : ℝ)))
  filter_upwards [ht', eventually_gt_atTop 0] with x hx hpos
  change K * (log x / x ^ (1 - σ)) < 1 / 2 at hx
  rw [Real.rpow_sub hpos, Real.rpow_one, div_div_eq_mul_div] at hx
  exact le_of_eq_of_le (by ring) hx.le

/-- Prime powers at the upper endpoint cost at most a constant times `√x`. -/
private theorem primeCounting_lower_of_psi_sub {A D x y z σ : ℝ}
    (hx : 4 ≤ x) (hxz : x ≤ z) (hyz : y ≤ z) (hz : z ≤ 4 * x) (hl : 1 ≤ log x)
    (hs : √x ≤ x ^ σ) (hD : ψ y - θ y ≤ D * √y)
    (hmain : (A + 2 * max D 0 + 3) * x ^ σ * log x ≤ ψ y - ψ x + A * x ^ σ * log x) :
    x ^ σ < (Nat.primeCounting ⌊z⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have herr : ψ y - θ y ≤ 2 * max D 0 * x ^ σ * log x := by
    have hy : √y ≤ 2 * x ^ σ := by
      refine (sqrt_le_sqrt (hyz.trans hz)).trans ?_
      rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 from
        (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
      gcongr
    refine hD.trans ?_
    calc
      D * √y ≤ max D 0 * (2 * x ^ σ) := by gcongr; exact le_max_left _ _
      _ = 2 * max D 0 * x ^ σ := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  have hθ : x ^ σ * log (x ^ 2) < θ z - θ x := by
    rw [log_pow, Nat.cast_ofNat]
    linarith [theta_mono hyz, theta_le_psi x, mul_pos (rpow_pos_of_pos hx₀ σ) hl₀]
  have hB : 1 < x ^ 2 := one_lt_pow₀ (by linarith) (by decide)
  have hz' : z ≤ x ^ 2 := hz.trans (by nlinarith)
  rw [primeCounting_sub_eq_card_filter_Ioc hxz]
  exact ((lt_div_iff₀ (log_pos hB)).mpr hθ).trans_le (theta_sub_theta_div_log_le_card hz' hB)

/-- Cramér's counting conclusion from a lower estimate for `ψ` in geometric windows.
The factor `1 + δ` is applied twice, so the interval length is at most `3δx`. -/
theorem exists_lt_primeCounting_sub_of_psi_geometric {σ A : ℝ} (hσ : 1 / 2 ≤ σ)
    (hσ' : σ < 1) (hA : 0 ≤ A)
    (hψ : ∀ {x δ : ℝ}, 1 ≤ x → 1 ≤ log x → 0 < δ → δ ≤ 1 / 2 → 1 ≤ δ * x ^ σ →
      x * δ ≤ ψ (x * (1 + δ) * (1 + δ)) - ψ x + A * x ^ σ * log x) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → x ^ σ <
      (Nat.primeCounting ⌊x + C * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨D, hD⟩ := psi_sub_theta_le_mul_sqrt
  let K := A + 2 * max D 0 + 3
  have hK : 1 ≤ K := by unfold K; linarith [le_max_right D 0]
  have hK₀ : 0 < K := by linarith
  refine extend_primeCounting_lower (by linarith) (K := 3 * K) (by positivity) ?_
  filter_upwards [eventually_ge_atTop 4, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_short_step (K := K) hσ'] with x hx hl hδ
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have hs : √x ≤ x ^ σ := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le hx₁ hσ
  let δ := K * x ^ σ * log x / x
  change δ ≤ 1 / 2 at hδ
  have hδ₀ : 0 < δ := div_pos (mul_pos (mul_pos hK₀ (rpow_pos_of_pos hx₀ _)) hl₀) hx₀
  have he : x * δ = K * x ^ σ * log x := mul_div_cancel₀ _ hx₀.ne'
  have hδ₁ : 1 ≤ δ * x ^ σ := by
    rw [← mul_le_mul_iff_right₀ hx₀, mul_one, ← mul_assoc, he]
    calc
      x = √x * √x := (mul_self_sqrt hx₀.le).symm
      _ ≤ K * x ^ σ * log x * x ^ σ := by
        exact mul_le_mul (hs.trans ((le_mul_of_one_le_left (by positivity) hK).trans
          (le_mul_of_one_le_right (by positivity) hl))) hs (by positivity) (by positivity)
  let y := x * (1 + δ) * (1 + δ)
  let z := x + 3 * K * x ^ σ * log x
  have hyz : y ≤ z := by
    have ht : δ ≤ 1 := by linarith
    unfold y z
    nlinarith [mul_nonneg (mul_pos hx₀ hδ₀).le (sub_nonneg.mpr ht)]
  have hz : z ≤ 4 * x := by
    have ht : δ ≤ 1 := by linarith
    unfold z
    linarith [mul_le_of_le_one_right hx₀.le ht]
  have hmain := hψ hx₁ hl hδ₀ hδ hδ₁
  change x * δ ≤ ψ y - ψ x + A * x ^ σ * log x at hmain
  rw [he] at hmain
  exact primeCounting_lower_of_psi_sub hx (le_add_of_nonneg_right (by positivity)) hyz hz
    hl hs (hD y) hmain

end Chebyshev

end

/-!
## Cramér's theorem on primes in short intervals

Under the Riemann hypothesis, some constant `C > 0` works for every real `x ≥ 2`:
there are more than `√x` primes in `(x, x + C √x log x]`. In particular consecutive
primes have gaps bounded by `C √p log p`, where `p` is the smaller prime.

We take a second difference of the first Riesz sum at the geometric progression
`x, xr, xr²`. On the prime side the difference is supported on `(x, xr²]`.
On the zero side the factors `r^ρ - 1` and `r^ρ - r` cancel both denominators at low
height, saving one logarithm compared with subtracting two global ψ estimates.

## References

* A. W. Dudek, *On the Riemann Hypothesis and the Difference Between Primes*,
  arXiv:1402.6417v2, Theorem 1, for Cramér's theorem and the gap bound.
  The geometric window here replaces the additive window used in that paper.
-/

section

open Real
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

open LFunctions PrimitiveDirichletCharacter

/-- The affine part of the main term disappears under the geometric difference.
The remaining `y log y` term contributes `x r (r - 1) log r`. -/
private theorem riesz_main_le_psi_geometric {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) :
    let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
    x * (r - 1) * (r - 1) ≤ (r - 1) * (ψ (x * r * r) - ψ x) +
      ‖R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x‖ := by
  intro R
  let S := rieszSum (fun n ↦ (Λ n : ℂ))
  have hx₀ : 0 < x := by linarith
  have hr₀ : 0 < r := by linarith
  have h₁ := le_mul_of_one_le_right hx₀.le hr
  have h₂ := le_mul_of_one_le_right (hx₀.le.trans h₁) hr
  have hS : ‖S (x * r * r) - (1 + r : ℂ) * S (x * r) + (r : ℂ) * S x‖ ≤
      (r - 1) * (ψ (x * r * r) - ψ x) := by
    rw [Chebyshev.psi_sub_psi_eq_sum_Ioc (h₁.trans h₂)]
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using
      norm_rieszSum_geometric_sub_le (fun n ↦ (Λ n : ℂ)) hx₀.le hr
  have he : ((x * (r - 1) * (r * log r) : ℝ) : ℂ) =
      (S (x * r * r) - (1 + r : ℂ) * S (x * r) + (r : ℂ) * S x) -
      (R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x) := by
    unfold R S
    rw [rieszRemainder_one, rieszRemainder_one, rieszRemainder_one,
      log_mul (mul_pos hx₀ hr₀).ne' hr₀.ne', log_mul hx₀.ne' hr₀.ne']
    push_cast
    ring
  calc
    _ ≤ x * (r - 1) * (r * log r) :=
      mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log hr₀.le)
        (mul_nonneg hx₀.le (sub_nonneg.mpr hr))
    _ ≤ ‖((x * (r - 1) * (r * log r) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by rw [he]; exact (norm_sub_le ..).trans (add_le_add_left hS _)

/-- With cutoff `T = 1 / δ`, division by the height of the prime window costs just
`O(x^σ log x)`. A bounded correction is absorbed using `1 ≤ δ x^σ`. -/
theorem exists_psi_geometric_lower_of_zeroFreeRightOf {σ : ℝ} (hσ : σ ≤ 1)
    (hz : ZeroFreeRightOf σ riemannZeta) :
    ∃ A ≥ (0 : ℝ), ∀ {x δ : ℝ}, 1 ≤ x → 1 ≤ log x → 0 < δ → δ ≤ 1 / 2 →
      1 ≤ δ * x ^ σ →
      x * δ ≤ ψ (x * (1 + δ) * (1 + δ)) - ψ x + A * x ^ σ * log x := by
  obtain ⟨C, hC, B, hB, hR⟩ := exists_norm_rieszRemainder_one_geometric_sub_le
  refine ⟨2 * C + B, by positivity, fun {x δ} hx₁ hl hδ hδ' hδx ↦ ?_⟩
  have hT : 2 ≤ δ⁻¹ := by rw [← one_div, le_div_iff₀ hδ]; linarith
  have hTx : δ⁻¹ ≤ x := by
    refine (show δ⁻¹ ≤ x ^ σ by rw [← one_div, div_le_iff₀ hδ, mul_comm]; exact hδx).trans ?_
    exact rpow_le_self_of_one_le hx₁ hσ
  have ht := hR hz hx₁ (r := 1 + δ) (by linarith) (by linarith) hT
    (by rw [add_sub_cancel_left, inv_mul_cancel₀ hδ.ne'])
  have hm := riesz_main_le_psi_geometric hx₁ (r := 1 + δ) (by linarith)
  dsimp only at ht hm
  rw [add_sub_cancel_left] at hm
  have hlog : 1 + log δ⁻¹ ≤ 2 * log x := by linarith [log_le_log (by positivity) hTx]
  have hErr : C * x ^ σ * ((1 + log δ⁻¹) / δ⁻¹) + B ≤ δ * ((2 * C + B) * x ^ σ * log x) := by
    rw [div_inv_eq_mul]
    calc
      _ ≤ C * x ^ σ * (2 * log x * δ) + B * (δ * x ^ σ * log x) := by
        refine add_le_add ?_ (le_mul_of_one_le_right hB
          (one_le_mul_of_one_le_of_one_le hδx hl))
        gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hδ
  rw [mul_add, mul_comm δ (x * δ)]
  exact hm.trans (add_le_add le_rfl (ht.trans hErr))

/-- A zero-free half-plane yields a prime count in intervals at the corresponding
scale, uniformly in the real starting point. -/
theorem exists_lt_primeCounting_sub_of_zeroFreeRightOf {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    (hσ' : σ < 1) (hz : ZeroFreeRightOf σ riemannZeta) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → x ^ σ <
      (Nat.primeCounting ⌊x + C * x ^ σ * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  obtain ⟨A, hA, h⟩ := exists_psi_geometric_lower_of_zeroFreeRightOf hσ'.le hz
  exact Chebyshev.exists_lt_primeCounting_sub_of_psi_geometric hσ hσ' hA h

/-- **Cramér's theorem.** Under RH, for one positive constant `C` and every real
`x ≥ 2`, more than `√x` primes lie in `(x, x + C √x log x]`. -/
theorem cramer_primeCounting_of_riemannHypothesis (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → √x <
      (Nat.primeCounting ⌊x + C * √x * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ := by
  simpa only [sqrt_eq_rpow] using exists_lt_primeCounting_sub_of_zeroFreeRightOf
    le_rfl (by norm_num) (riemannHypothesis_iff_zeroFreeRightOf.mp h)

/-- **Cramér's prime gap bound.** This uses the zero-based enumeration of primes,
so the bound includes the first gap from `2` to `3`. -/
theorem cramer_primeGap_of_riemannHypothesis (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, let p : ℝ := Nat.nth Nat.Prime n
      (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ C * √p * log p := by
  obtain ⟨C, hC, hc⟩ := cramer_primeCounting_of_riemannHypothesis h
  refine ⟨C, hC, fun n ↦ ?_⟩
  let p := Nat.nth Nat.Prime n
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hπ := sub_pos.mp ((sqrt_nonneg (p : ℝ)).trans_lt (hc p hp))
  rw [Nat.floor_natCast, Nat.cast_lt] at hπ
  rw [show Nat.primeCounting p = n + 1 from Nat.primeCounting_nth_prime n] at hπ
  have hnext := Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) hπ)
  rw [sub_le_iff_le_add', ← Nat.le_floor_iff (by positivity)]
  exact hnext

/-- With a single constant, one gets a prime up to and including the starting
point and a strictly larger prime in the forward interval. -/
theorem cramer_intervals_of_riemannHypothesis (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      (∃ p : ℕ, p.Prime ∧ x - C * √x * log x < p ∧ (p : ℝ) ≤ x) ∧
      (∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + C * √x * log x) := by
  obtain ⟨C, hC, hg⟩ := cramer_primeGap_of_riemannHypothesis h
  refine ⟨C, hC, fun x hx ↦ Nat.exists_primes_of_nth_prime_gap_le (b := 2)
    ⟨2, Nat.prime_two, by norm_num, by simpa⟩ fun n hn hnx ↦ ?_⟩
  refine (hg n).trans ?_
  have h₀ : 0 < (Nat.nth Nat.Prime n : ℝ) := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ (Nat.nth Nat.Prime n : ℝ))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hnx) hC.le)
    (log_le_log h₀ hnx) hl (by positivity)

end TauCeti

end

/-! ## Apply the community theorem -/

open Real

/-- More than `√x` primes in a forward interval, for every real `x ≥ 2`. -/
theorem cramerPrimeCounting :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → √x <
      (Nat.primeCounting ⌊x + C * √x * log x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ :=
  TauCeti.cramer_primeCounting_of_riemannHypothesis riemannHypothesis

/-- Every gap between consecutive primes, starting with the gap between 2 and 3. -/
theorem cramerPrimeGap :
    ∃ C > (0 : ℝ), ∀ n : ℕ, let p : ℝ := Nat.nth Nat.Prime n
      (Nat.nth Nat.Prime (n + 1) : ℝ) - p ≤ C * √p * log p :=
  TauCeti.cramer_primeGap_of_riemannHypothesis riemannHypothesis

/-- Primes on both sides of every real `x ≥ 2`, with the left interval including `x`. -/
theorem cramerIntervals :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      (∃ p : ℕ, p.Prime ∧ x - C * √x * log x < p ∧ (p : ℝ) ≤ x) ∧
      (∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x + C * √x * log x) :=
  TauCeti.cramer_intervals_of_riemannHypothesis riemannHypothesis
