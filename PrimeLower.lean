/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Cramer
public import TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A one-sided second term for the prime counting function

A fixed-modulus prime number theorem with two powers of log saved suffices.
Retaining the change in logarithmic weight on primes up to half the endpoint
gives the positive lower-order term needed for two comparable arguments.
-/

public section

open Filter Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- A prime from the interval costs at least the logarithm of the left endpoint. -/
theorem primeCounting_sub_mul_log_le_psi_sub {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ((Nat.primeCounting ⌊y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) * log x ≤ ψ y - ψ x := by
  rw [primeCounting_sub_eq_card_filter_Ioc hxy, psi_sub_psi_eq_sum_Ioc hxy, ← nsmul_eq_mul,
    ← sum_const, sum_filter]
  refine sum_le_sum fun p hp ↦ ?_
  split_ifs with h
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h]
    exact log_le_log hx ((Nat.floor_lt hx.le).mp (mem_Ioc.mp hp).1).le
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- In the fixed modulus one, the available PNT and the elementary prime-power
bound make the error in θ smaller than any fixed multiple of `x / log x`. -/
private theorem eventually_theta_lower :
    ∀ᶠ x : ℝ in atTop, x - x / (100 * log x) ≤ θ x := by
  obtain ⟨C, hC, h⟩ := exists_abs_psiAP_sub_div_totient_le_div_log_pow 1 2
  have ht := (isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 400)
  filter_upwards [eventually_ge_atTop 3, tendsto_log_atTop.eventually
    (eventually_ge_atTop (200 * C)), ht] with x hx hlog ht'
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have h₁ := h 1 isUnit_one x hx
  simp only [psiAP_one, Nat.totient_one, Nat.cast_one, div_one] at h₁
  have h₂ := abs_psi_sub_theta_le_sqrt_mul_log (show 1 ≤ x by linarith)
  change ‖log x ^ (2 : ℝ)‖ ≤ 1 / 400 * ‖x ^ (1 / 2 : ℝ)‖ at ht'
  rw [rpow_two, ← sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (sq_nonneg _), abs_of_nonneg (sqrt_nonneg _)] at ht'
  have h₃ : 2 * √x * log x ≤ x / (200 * log x) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ht' (sqrt_nonneg x), sq_sqrt hx₀.le]
  have h₄ : C * x / log x ^ 2 ≤ x / (200 * log x) := by
    field_simp
    simpa only [mul_comm C 200] using hlog
  simp only [div_mul_eq_div_div_swap] at h₃ h₄ ⊢
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, h₃, h₄]

/-- Using half the primes' range twice, with the smaller logarithm first. -/
private theorem theta_add_half_le {x : ℝ} (hx : 0 < x) :
    θ x + Nat.primeCounting ⌊x / 2⌋₊ * log 2 ≤ Nat.primeCounting ⌊x⌋₊ * log x := by
  have h := theta_sub_theta_le_card_mul_log (y := x / 2) (le_refl x)
  rw [← primeCounting_sub_eq_card_filter_Ioc (by linarith : x / 2 ≤ x)] at h
  have h' := theta_le_pi_mul_log' (x / 2)
  rw [log_div hx.ne' (by norm_num)] at h'
  linarith only [h, h']

/-- A lower bound with positive second term, uniformly for large real `x`. -/
theorem eventually_primeCounting_mul_log_lower :
    ∀ᶠ x : ℝ in atTop, x + x / (8 * log x) ≤ Nat.primeCounting ⌊x⌋₊ * log x := by
  have ht : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  filter_upwards [eventually_theta_lower, ht.eventually eventually_theta_lower,
    eventually_ge_atTop 4] with x hx hhalf hx'
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have hh : 1 / 2 ≤ log (x / 2) := by
    linarith [log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ x / 2 by linarith)]
  have h₀ : θ (x / 2) ≥ x / 3 := by
    refine le_trans ?_ hhalf
    rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < 100 * log (x / 2))]
    nlinarith
  have h₁ : x / 3 ≤ Nat.primeCounting ⌊x / 2⌋₊ * log x := by
    exact (h₀.trans (theta_le_pi_mul_log' _)).trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by linarith)) (by positivity))
  have h₂ : x / (3 * log x) ≤ Nat.primeCounting ⌊x / 2⌋₊ :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₃ := mul_le_mul h₂ (show 1 / 2 ≤ log 2 by linarith [log_two_gt_d9])
    (by norm_num) (by positivity)
  refine le_trans ?_ (theta_add_half_le hx₀)
  simp only [div_mul_eq_div_div_swap] at hx h₃ ⊢
  linarith only [hx, h₃, div_nonneg hx₀.le hl.le]

end Chebyshev
