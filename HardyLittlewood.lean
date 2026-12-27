/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import UpperInterval
public import PrimeLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subadditivity of the prime counting function in the single-log range

Under RH we prove `π(x+y) ≤ π(x) + π(y)` for all large `x` and every `y`
between `(3/2) √x log x` and `x`. Here the counting function at a real
argument uses the natural floor. No estimate at smaller `y` is assumed.
-/

public section

open Filter Real
open scoped Chebyshev

namespace Erdos855

/-- Near the square-root scale we can lose almost a factor of two in ψ.
The free parameter `D = 7/2` trades the smoothing cost against the zero sum. -/
private theorem short_psi_upper (h : RiemannHypothesis) {x y : ℝ}
    (hx : 6 ≤ x) (hl : 1000000 ≤ log x) (hy : 0 < y) (hyx : y ≤ x)
    (hw : 3 / 2 * √x * log x ≤ y) (ht : y / x ≤ 1 / 1000) :
    ψ (x + y) - ψ x ≤ 399 / 200 * y := by
  have hr := sqrt_nonneg x
  have hl₀ : 0 ≤ log x := by linarith
  have hc := mul_le_mul_of_nonneg_left hl hr
  have hd : 2 ^ 15 * (7 / 2) * √x ≤ y := by linarith
  refine (TauCeti.psi_sub_le_of_riemannHypothesis h hx hy hyx (by norm_num) hd).trans ?_
  have ht₁ := mul_le_mul_of_nonneg_right ht hy.le
  have ht₂ := mul_le_mul_of_nonneg_right ht (mul_nonneg hl₀ hr)
  linarith only [hc, ht₁, ht₂, hw, hy]

/-- The logarithmic denominator in the comparison is cheap in the long range. -/
private theorem long_psi_upper (h : RiemannHypothesis) {x y : ℝ}
    (hx : 6 ≤ x) (hl : 1000000 ≤ log x) (hy : 0 < y) (hyx : y ≤ x)
    (hw : 40 * √x * log x ^ 4 ≤ y) :
    ψ (x + y) - ψ x ≤ y + y / (10 * log x) := by
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have hr := sqrt_nonneg x
  have h₁ : 1 ≤ log x := by linarith
  have ht : y / x ≤ 1 := (div_le_one hx₀).mpr hyx
  have hd : 2 ^ 15 * log x ^ 2 * √x ≤ y := by
    refine le_trans ?_ hw
    have hf : 2 ^ 15 ≤ 40 * log x ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hf (mul_nonneg (sq_nonneg (log x)) hr)]
  refine (TauCeti.psi_sub_le_of_riemannHypothesis h hx hy hyx (one_le_pow₀ h₁) hd).trans ?_
  have ha : (1 + y / x) / log x ^ 2 * y ≤ y / (20 * log x) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hl hx₀.le]
  have hb : (5 + log x ^ 2 + y / x) / 8 * log x + 1 ≤ 2 * log x ^ 3 := by
    have h₂ : 1 ≤ log x ^ 2 := one_le_pow₀ h₁
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ hl₀.le,
      mul_le_mul_of_nonneg_right ht hl₀.le]
  have hc : 2 * log x ^ 3 * √x ≤ y / (20 * log x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hw]
  have he := (mul_le_mul_of_nonneg_right hb hr).trans hc
  simp only [div_mul_eq_div_div_swap] at ha he ⊢
  linarith only [ha, he]

/-- The split point can lie strictly between the two regimes. -/
private theorem eventually_split :
    ∀ᶠ x : ℝ in atTop, 40 * √x * log x ^ 4 ≤ x ^ (501 / 1000 : ℝ) ∧
      x ^ (501 / 1000 : ℝ) / x ≤ 1 / 1000 := by
  have ht := (isLittleO_log_rpow_rpow_atTop 4
    (by norm_num : (0 : ℝ) < 1 / 1000)).bound (by norm_num : (0 : ℝ) < 1 / 40)
  have hu := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 499 / 1000)).eventually
    (eventually_ge_atTop 1000)
  filter_upwards [eventually_gt_atTop 1, ht, hu] with x hx h₁ h₂
  have hx₀ := zero_lt_one.trans hx
  change ‖log x ^ (4 : ℝ)‖ ≤ 1 / 40 * ‖x ^ (1 / 1000 : ℝ)‖ at h₁
  rw [show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h₁
  constructor
  · rw [show (501 / 1000 : ℝ) = 1 / 2 + 1 / 1000 by norm_num,
      rpow_add hx₀, ← sqrt_eq_rpow]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg x)]
  · rw [div_le_div_iff₀ hx₀ (by norm_num : (0 : ℝ) < 1000), one_mul]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ x ^ (501 / 1000 : ℝ))).trans_eq ?_
    rw [← rpow_add hx₀, show (501 / 1000 : ℝ) + 499 / 1000 = 1 by norm_num, rpow_one]


/-- The count on the right has room for a positive gap in both regimes. -/
private theorem psi_sub_add_margin_le (h : RiemannHypothesis) {x y : ℝ}
    (hx : 6 ≤ x) (hl : 1000000 ≤ log x) (hy : 1 < y) (hyx : y ≤ x)
    (hw : 3 / 2 * √x * log x ≤ y)
    (hs : 40 * √x * log x ^ 4 ≤ x ^ (501 / 1000 : ℝ) ∧ x ^ (501 / 1000 : ℝ) / x ≤ 1 / 1000)
    (hp : y + y / (8 * log y) ≤ Nat.primeCounting ⌊y⌋₊ * log y) :
    ψ (x + y) - ψ x + y / (40 * log y) ≤ Nat.primeCounting ⌊y⌋₊ * log x := by
  have hx₀ : 0 < x := by linarith
  have hy₀ := zero_lt_one.trans hy
  have hly := log_pos hy
  have hlog := log_le_log hy₀ hyx
  have hm : 0 ≤ y / log y := div_nonneg hy₀.le hly.le
  rcases le_total y (x ^ (501 / 1000 : ℝ)) with h₁ | h₁
  · have ht := (div_le_div_of_nonneg_right h₁ hx₀.le).trans hs.2
    have ha := short_psi_upper h hx hl hy₀ hyx hw ht
    have hb := log_le_log hy₀ h₁
    rw [log_rpow hx₀] at hb
    have hc : 399 / 200 * log y ≤ log x := by linarith
    have hd : 399 / 200 * (Nat.primeCounting ⌊y⌋₊ * log y) ≤
        Nat.primeCounting ⌊y⌋₊ * log x := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    simp only [div_mul_eq_div_div_swap] at hp ⊢
    linarith only [ha, hd, hp, hm]
  · have ha := long_psi_upper h hx hl hy₀ hyx (hs.1.trans h₁)
    have hb := mul_le_mul_of_nonneg_left hlog
      (by positivity : 0 ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ))
    have hc := div_le_div_of_nonneg_left hy₀.le hly hlog
    simp only [div_mul_eq_div_div_swap] at ha hp ⊢
    linarith only [ha, hb, hp, hc]

/-- A uniform quantitative form of the second Hardy–Littlewood inequality.
For real arguments the prime counts are evaluated at their floors. -/
theorem eventually_defect_of_riemannHypothesis (h : RiemannHypothesis) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 3 / 2 * √x * log x ≤ y → y ≤ x →
      (Nat.primeCounting ⌊x + y⌋₊ : ℝ) + y / (40 * log y * log x) ≤
        Nat.primeCounting ⌊x⌋₊ + (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp Chebyshev.eventually_primeCounting_mul_log_lower
  filter_upwards [eventually_ge_atTop 6, eventually_split,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1000000),
    tendsto_log_atTop.eventually (eventually_ge_atTop Y)] with x hx hs hl hlog
  intro y hw hyx
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have h₁ : 1 ≤ √x := by exact le_sqrt_of_sq_le (by linarith)
  have h₂ : log x ≤ y := by
    linarith [mul_le_mul_of_nonneg_right h₁ hl₀.le]
  have hy : 1 < y := by linarith
  have hψ := psi_sub_add_margin_le h hx hl hy hyx hw hs (hY y (hlog.trans h₂))
  have hp := Chebyshev.primeCounting_sub_mul_log_le_psi_sub hx₀
    (show x ≤ x + y by linarith)
  rw [div_mul_eq_div_div]
  apply le_of_mul_le_mul_right _ hl₀
  rw [add_mul, div_mul_cancel₀ _ hl₀.ne']
  linarith only [hψ, hp]

section

open scoped Nat.Prime

/-- A single logarithm in the lower endpoint and an explicit positive margin. -/
theorem defect_of_riemannHypothesis (h : RiemannHypothesis) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 3 / 2 * √x * log x ≤ y → y ≤ x →
      (π (x + y) : ℝ) + y / (40 * log y * log x) ≤ π x + (π y : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_defect_of_riemannHypothesis h)] with x hx
  intro y hw hyx
  simpa only [← Nat.cast_add, Nat.floor_natCast] using
    hx y hw (Nat.cast_le.mpr hyx)

/-- In particular, subadditivity is strict throughout the single-log range. -/
theorem strict_of_riemannHypothesis (h : RiemannHypothesis) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 3 / 2 * √x * log x ≤ y → y ≤ x →
      π (x + y) < π x + π y := by
  filter_upwards [defect_of_riemannHypothesis h, tendsto_natCast_atTop_atTop.eventually
    (tendsto_log_atTop.eventually (eventually_ge_atTop 2)),
    eventually_ge_atTop 1] with x hx hl hx₁
  intro y hw hyx
  have h₁ : 1 ≤ √(x : ℝ) := le_sqrt_of_sq_le (by norm_cast)
  have hlx : 0 < log x := by linarith
  have hy : 1 < (y : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right h₁ hlx.le]
  have hly := log_pos hy
  have hp : 0 < (y : ℝ) / (40 * log y * log x) := by
    have : 0 < (y : ℝ) := by linarith
    positivity
  have hh := (lt_add_of_pos_right (π (x + y) : ℝ) hp).trans_le (hx y hw hyx)
  exact_mod_cast hh

end

end Erdos855
