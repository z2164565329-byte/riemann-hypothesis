/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import PrimeWindow
public import ShortRoot
public import Cramer
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Main

/-!
# A prime between the squares of R and R + log R − 39/20

Apply the geometric window at the smaller step in `ShortRoot`. Here we keep
the exact main term before applying the zero and prime-power estimates.
The last theorem uses the community Lean proof of the Riemann hypothesis.
-/

public section

open Real
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

open LFunctions PrimitiveDirichletCharacter

/-- The affine part of the main term disappears under the geometric difference.
The remaining `y log y` term contributes `x r (r - 1) log r`. -/
theorem exact_main_le_psi_geometric {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) :
    let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
    x * (r - 1) * (r * log r) ≤ (r - 1) * (ψ (x * r * r) - ψ x) +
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
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  exact (norm_sub_le ..).trans (add_le_add_left hS _)

/-- A prime in the sharpened square-root window under RH. -/
theorem prime_in_root_window_of_riemannHypothesis (h : RiemannHypothesis)
    {R : ℝ} (hR : 256 ≤ R) :
    ∃ p : ℕ, p.Prime ∧ R ^ 2 < p ∧ (p : ℝ) ≤ (R + (log R - 39 / 20)) ^ 2 := by
  have hr : 0 < R := by linarith
  have hx : 1 ≤ R ^ 2 := by nlinarith
  let δ := (log R - 39 / 20) / R
  have hδ : δ * R = log R - 39 / 20 := div_mul_cancel₀ _ hr.ne'
  obtain ⟨_, hd, hd', _⟩ := PrimePowers.step_bounds hR hδ
  have ht := norm_rieszRemainder_geometric_le_of_riemannHypothesis h hx hd (by linarith)
  have hm := exact_main_le_psi_geometric hx (r := 1 + δ) (by linarith)
  dsimp only at ht hm
  rw [add_sub_cancel_left] at hm
  rw [sqrt_mul (sq_nonneg R), sqrt_sq hr.le] at ht
  have hb : δ ≤ (1 + δ) * log (1 + δ) := by
    simpa using self_sub_one_le_mul_log (show 0 ≤ 1 + δ by positivity)
  rw [← hδ]
  apply PrimePowers.prime_of_mass hR hδ
  apply PrimePowers.mass_of_geometric hR hδ
  rw [show (R + δ * R) ^ 2 = R ^ 2 * (1 + δ) * (1 + δ) by ring]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R ^ 2 * δ)).trans
    (hm.trans (by rw [add_assoc]; exact add_le_add_right ht _))

end TauCeti

/-- A prime between the squares of `R` and `R + log R − 39/20` for all real `R ≥ 256`. -/
theorem PrimePowers.root_window {R : ℝ} (hR : 256 ≤ R) :
    ∃ p : ℕ, p.Prime ∧ R ^ 2 < p ∧ (p : ℝ) ≤ (R + (log R - 39 / 20)) ^ 2 :=
  TauCeti.prime_in_root_window_of_riemannHypothesis riemannHypothesis hR
