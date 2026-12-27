/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Exceptions
import Main

/-!
# Erdős 855: two RH variants and their single-log strengthenings

The statements of the two RH variants follow Google DeepMind's Formal Conjectures,
`FormalConjectures/ErdosProblems/855.lean`, © 2026 The Formal Conjectures Authors,
Apache 2.0. They correspond to Corollaries 1.2 and 1.5 of Chahal, Elma, Fellini,
Vatwani and Vo, arXiv:2503.02766. The proofs use a mixed first Riesz sum.

The results below do not settle the unrestricted eventual conjecture. The main
theorems in this file use the Lean community proof of RH and have no RH hypothesis.
-/

public section

open Filter Asymptotics
open scoped Nat.Prime

namespace Erdos855

/-- For large `x`, the new interval starts at most a `1/M` fraction of the
old lower endpoint, for every fixed `M > 0`. -/
theorem threshold_comparison (M ε : ℝ) (hM : 0 < M) (hε : 0 ≤ ε) :
    ∀ᶠ x : ℝ in atTop, M * (3 / 2 * Real.sqrt x * Real.log x) ≤
      (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (6 * Real.pi * M))] with x hx
  have hl : 0 < Real.log x := lt_of_lt_of_le (by positivity) hx
  rw [le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ Real.sqrt x * Real.log x)
  have h₂ : 0 ≤ ε * Real.sqrt x * Real.log x ^ 2 := by positivity
  linarith only [h₁, h₂]

/-- The RH range in the Formal Conjectures file, recovered as a corollary. -/
theorem erdos_855.variants.riemann_hypothesis (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (2 + ε) * Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) ≤ y → y ≤ x →
        π (x + y) ≤ π x + π y := by
  filter_upwards [strict_of_riemannHypothesis hRH, tendsto_natCast_atTop_atTop.eventually
    (threshold_comparison 1 ε one_pos hε.le)] with x hx hc
  intro y hy hyx
  rw [one_mul] at hc
  exact (hx y (hc.trans hy) hyx).le

/-- The RH exceptional-set bound in the Formal Conjectures file. -/
theorem erdos_855.variants.riemann_hypothesis_exceptions (hRH : RiemannHypothesis) :
    (fun X : ℕ => ((((Finset.Icc 2 X ×ˢ Finset.Icc 2 X).filter fun p : ℕ × ℕ =>
        p.2 ≤ p.1 ∧ π p.1 + π p.2 < π (p.1 + p.2)).card : ℕ) : ℝ)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 2 := by
  refine (exceptions_isBigO_of_riemannHypothesis hRH).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))] with X hX
  have hl : 0 ≤ Real.log X := zero_le_one.trans hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- The single-log range with a quantitative lower bound for the difference. -/
theorem single_log_margin :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 3 / 2 * Real.sqrt x * Real.log x ≤ y → y ≤ x →
      (π (x + y) : ℝ) + y / (40 * Real.log y * Real.log x) ≤ π x + (π y : ℝ) :=
  defect_of_riemannHypothesis riemannHypothesis

/-- Every interval in the single-log range contains strictly fewer primes
than the initial interval of the same length. -/
theorem single_log_strict :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 3 / 2 * Real.sqrt x * Real.log x ≤ y → y ≤ x →
      π (x + y) < π x + π y :=
  strict_of_riemannHypothesis riemannHypothesis

/-- A single log in the exceptional-set bound, counting even the ties. -/
theorem single_log_bound_including_ties :
    ∀ᶠ X : ℕ in atTop, ((weakPairs X).card : ℝ) ≤
      3 / 2 * ((X : ℝ) ^ (3 / 2 : ℝ) * Real.log X) :=
  weakPairs_le_of_riemannHypothesis riemannHypothesis

/-- The single-log estimate in the original counting convention. -/
theorem single_log_exceptions :
    (fun X : ℕ ↦ ((exceptions X).card : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X :=
  exceptions_isBigO_of_riemannHypothesis riemannHypothesis

end Erdos855
