/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import LocalPrimePowers
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.NumberTheory.Chebyshev.Basic

/-!
# Short intervals on the square-root scale

For `R ≥ 256`, take the additive step `D = log R - 39/20` on the root scale.
The geometric Riesz estimate leaves more than `(11/25) R` of von Mangoldt mass
in `(R²,(R+D)²]`. Squares and higher powers together cost at most `(2/5) R`.
-/

public section

namespace PrimePowers

open Real Finset
open scoped Chebyshev

private theorem log_size {R : ℝ} (hR : 256 ≤ R) :
    11 / 2 ≤ log R ∧ (log R) ^ 2 ≤ R / 8 := by
  have hr : 0 < R := by linarith
  have hl := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 8)
    (show (2 : ℝ) ^ 8 ≤ R by norm_num; exact hR)
  rw [log_pow, Nat.cast_ofNat] at hl
  have hu : 11 / 2 ≤ log R := by linarith [log_two_gt_d9]
  refine ⟨hu, ?_⟩
  have hs : 16 ≤ √R := le_sqrt_of_sq_le (by norm_num; exact hR)
  have ht := log_le_sub_one_of_pos (by positivity : 0 < √R / 2 ^ 4)
  rw [log_div (by positivity) (by norm_num), log_sqrt hr.le, log_pow, Nat.cast_ofNat] at ht
  have h : log R ≤ 7 / 20 * √R := by linarith [log_two_lt_d9]
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ log R) h 2
  rw [mul_pow, sq_sqrt hr.le] at hh
  linarith

theorem step_bounds {R δ : ℝ} (hR : 256 ≤ R) (hδ : δ * R = log R - 39 / 20) :
    7 / 2 ≤ δ * R ∧ 0 < δ ∧ δ ≤ 1 / 40 ∧ δ * log R ≤ 1 / 8 := by
  obtain ⟨hl, hl'⟩ := log_size hR
  have hr : 0 < R := by linarith
  have hd : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ * R) hr.le
  have h : δ * log R ≤ 1 / 8 := by
    apply le_of_mul_le_mul_right _ hr
    rw [mul_right_comm, hδ]
    nlinarith
  exact ⟨by linarith, hd, by nlinarith, h⟩

private theorem log_step {D : ℝ} (hD : 7 / 2 ≤ D) : 31 / 25 ≤ log D := by
  have h := self_sub_one_le_mul_log (by norm_num : (0 : ℝ) ≤ 7 / 8)
  have hl := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2 * (7 / 8))
    (show (2 : ℝ) ^ 2 * (7 / 8) ≤ D by linarith)
  rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at hl
  linarith [log_two_gt_d9]

private theorem log_two_pi : 181 / 100 ≤ log (2 * π) := by
  have h := self_sub_one_le_mul_log (by norm_num : (0 : ℝ) ≤ 6 / 5)
  have hl := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5 * (6 / 5))
    (show (2 : ℝ) ^ 5 * (6 / 5) ≤ (2 * π) ^ 2 by nlinarith [pi_gt_d2])
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hl
  linarith [log_two_gt_d9]

private theorem weight {R δ : ℝ} (hR : 256 ≤ R) (hδ : δ * R = log R - 39 / 20) :
    √(1 + δ) * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π)) ≤
      δ * R - 9 / 20 := by
  obtain ⟨hD, hd, hd', ht⟩ := step_bounds hR hδ
  have hs : √(1 + δ) ≤ 1 + δ / 2 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hl := log_step hD
  rw [log_mul hd.ne' (by linarith)] at hl
  calc
    _ ≤ √(1 + δ) * (log R - 79 / 32) := by
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      linarith [one_half_lt_eulerMascheroniConstant, log_two_pi]
    _ ≤ (1 + δ / 2) * (log R - 79 / 32) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    _ ≤ _ := by linarith

/-- The zero weight and the contribution of the gamma poles together leave a
strict lower bound for the von Mangoldt mass. -/
theorem mass_of_geometric {R δ M : ℝ} (hR : 256 ≤ R) (hδ : δ * R = log R - 39 / 20)
    (h : R ^ 2 * δ * δ ≤ δ * M +
      R * √(1 + δ) * (δ * (1 + 5 * δ / 2 - log δ - eulerMascheroniConstant - log (2 * π))) +
      6 / (R ^ 2) ^ 2) : 11 / 25 * R < M := by
  obtain ⟨hD, hd, _⟩ := step_bounds hR hδ
  have hw := mul_le_mul_of_nonneg_left (weight hR hδ) (by linarith : 0 ≤ δ * R)
  have hg : 6 / (R ^ 2) ^ 2 < δ * R / 100 := by
    refine lt_of_lt_of_le (b := 1 / 100) ?_ (by linarith)
    rw [div_lt_iff₀ (by positivity)]
    have : 256 ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [h, hw, hg]

private theorem theta_short {R S : ℝ} (hR : 256 ≤ R) (hrs : R ≤ S) (hs : S ≤ 2 * R)
    (hS : S = R + (log R - 39 / 20)) : θ S - θ R ≤ R / 8 := by
  have hr : 0 < R := by linarith
  have hl := (log_size hR).1
  have hs₀ : 1 < S := by linarith
  have hls := log_pos hs₀
  have hu : log S ≤ log R + 7 / 10 := by
    have h := log_le_log (zero_lt_one.trans hs₀) hs
    rw [log_mul two_ne_zero hr.ne'] at h
    linarith [log_two_lt_d9]
  have hcard : ((#((Ioc ⌊R⌋₊ ⌊S⌋₊).filter Nat.Prime)) : ℝ) ≤ S - R + 1 := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hrs)]
    linarith [Nat.floor_le (by linarith : 0 ≤ S), Nat.lt_floor_add_one R]
  calc
    _ ≤ (#((Ioc ⌊R⌋₊ ⌊S⌋₊).filter Nat.Prime) : ℝ) * log S := by
      rw [Chebyshev.theta_sub_theta_eq_sum_Ioc hrs, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
      obtain ⟨hp, hpp⟩ := mem_filter.mp hp
      exact log_le_log (mod_cast hpp.pos) ((Nat.le_floor_iff' hpp.ne_zero).mp (mem_Ioc.mp hp).2)
    _ ≤ (S - R + 1) * (log R + 7 / 10) := mul_le_mul hcard hu hls.le (by linarith)
    _ ≤ (log R) ^ 2 := by rw [hS]; nlinarith
    _ ≤ _ := (log_size hR).2

/-- The cost of removing prime powers is bounded by the sum of two local costs.
Cubes and above have bases at most `R/6`, and squares have bases in `(R,S]`. -/
theorem prime_of_mass {R δ : ℝ} (hR : 256 ≤ R) (hδ : δ * R = log R - 39 / 20)
    (hm : 11 / 25 * R < ψ ((R + δ * R) ^ 2) - ψ (R ^ 2)) :
    ∃ p : ℕ, p.Prime ∧ R ^ 2 < p ∧ (p : ℝ) ≤ (R + δ * R) ^ 2 := by
  obtain ⟨hD, _, hd', _⟩ := step_bounds hR hδ
  let S := R + δ * R
  have hrs : R ≤ S := by unfold S; linarith
  have hr : 0 < R := by linarith
  have hs : S ≤ 41 / 40 * R := by unfold S; nlinarith
  have hs' := pow_le_pow_left₀ (hr.le.trans hrs) hs 2
  have ht : S ^ 2 ≤ (R / 6) ^ 3 := by
    nlinarith only [hs', mul_le_mul_of_nonneg_right hR (sq_nonneg R)]
  have h₁ := Chebyshev.psi_sub_psi_le_theta_sub_theta_add_local
    (by linarith : 1 ≤ R) hrs (by nlinarith) ht (by positivity) (by nlinarith)
  have h₂ := theta_short hR hrs (by linarith) (by unfold S; rw [hδ])
  have h₃ : θ (R / 6) ≤ 7 / 30 * R := by
    refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
    nlinarith [log_two_lt_d9]
  have hθ : 0 < θ (S ^ 2) - θ (R ^ 2) := by
    change 11 / 25 * R < ψ (S ^ 2) - ψ (R ^ 2) at hm
    linarith only [h₁, h₂, h₃, hm, hr]
  rw [Chebyshev.theta_sub_theta_eq_sum_Ioc (by gcongr : R ^ 2 ≤ S ^ 2)] at hθ
  obtain ⟨p, hp⟩ := nonempty_of_ne_empty (show (Ioc ⌊R ^ 2⌋₊ ⌊S ^ 2⌋₊).filter Nat.Prime ≠ ∅ by
    intro he
    rw [he, sum_empty] at hθ
    exact lt_irrefl _ hθ)
  obtain ⟨hi, hpr⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  exact ⟨p, hpr, (Nat.floor_lt (sq_nonneg _)).mp hl, (Nat.le_floor_iff' hpr.ne_zero).mp hu⟩

end PrimePowers
