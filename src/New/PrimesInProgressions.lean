-- The Dirichlet GRH proof in Main is Levent Alpöge's, with Claude.
module

public import New.ProgressionPsi
public import New.ProgressionCountingError

/-!
# Primes in arithmetic progressions with a square-root error

For any fixed positive modulus the same constant controls prime powers, the weighted
prime count and the ordinary prime count in every reduced residue class. All three
estimates hold at every real cutoff at least two. The last estimate gains one logarithm.
-/

public section

open Asymptotics Filter TauCeti DirichletCharacter

namespace Chebyshev

open TauCeti.Real (logIntegral)

/-- Simultaneous bounds, uniform both in the reduced class and in the exponent. -/
theorem exists_primeAP_error_bounds_of_zeroFreeRightOf (q : ℕ) [NeZero q] :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, 1 / 2 ≤ σ →
      (∀ χ : DirichletCharacter ℂ q, ZeroFreeRightOf σ χ.LFunction) →
      ∀ {a : ZMod q}, IsUnit a → ∀ {x : ℝ}, 2 ≤ x →
        |psiAP q a x - x / q.totient| ≤ C * x ^ σ * Real.log x ^ 2 ∧
        |thetaAP q a x - x / q.totient| ≤ C * x ^ σ * Real.log x ^ 2 ∧
        |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤ C * x ^ σ * Real.log x := by
  obtain ⟨C, hC, h⟩ := exists_abs_psiAP_sub_le_of_zeroFreeRightOf q
  refine ⟨5 * C + 28, by positivity, fun {σ} hσ hz {a} ha {x} hx ↦ ?_⟩
  have hψ {t : ℝ} (ht : 2 ≤ t) := h (by linarith : 0 ≤ σ) hz ha ht
  have hp := Real.rpow_nonneg (two_pos.trans_le hx).le σ
  refine ⟨(hψ hx).trans ?_, (abs_thetaAP_sub_div_totient_le_of_abs_psiAP_sub_le
    hx hσ (hψ hx)).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp)
      (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp)
      (sq_nonneg _)
  · exact abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_psiAP_sub_le hx hσ hC.le
      fun _ ht ↦ hψ ht.1

/-- The prime number theorem in arithmetic progressions with the von Koch errors.
This uses the Dirichlet GRH proved in the project. -/
theorem exists_primeAP_error_bounds (q : ℕ) [NeZero q] :
    ∃ C > (0 : ℝ), ∀ {a : ZMod q}, IsUnit a → ∀ {x : ℝ}, 2 ≤ x →
      |psiAP q a x - x / q.totient| ≤ C * √x * Real.log x ^ 2 ∧
      |thetaAP q a x - x / q.totient| ≤ C * √x * Real.log x ^ 2 ∧
      |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤ C * √x * Real.log x := by
  obtain ⟨C, hC, h⟩ := exists_primeAP_error_bounds_of_zeroFreeRightOf q
  have hg := dirichletGRH_all
  rw [grh_def] at hg
  refine ⟨C, hC, fun {a} ha {x} hx ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact h le_rfl (fun χ ↦ (dirichletGRH_iff_zeroFreeRightOf χ).mp (hg q χ)) ha hx

/-- The usual counting function for primes in a reduced residue class, with an
error of order at most `√x log x`. -/
theorem primeCountAP_sub_logIntegral_div_totient_isBigO_sqrt_mul_log
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    (fun x : ℝ ↦ (primeCountAP q a x : ℝ) - logIntegral x / q.totient) =O[atTop]
      (fun x : ℝ ↦ √x * Real.log x) := by
  obtain ⟨C, _, h⟩ := exists_primeAP_error_bounds q
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have := Real.log_pos (one_lt_two.trans_le hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ √x * Real.log x), ← mul_assoc]
  exact (h ha hx).2.2

end Chebyshev
