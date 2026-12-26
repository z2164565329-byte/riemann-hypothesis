-- The Dirichlet GRH proof in Main is Levent Alpöge's, with Claude.
module

public import New.AbelianERH
public import New.CharacterError
public import New.DirichletPrimeError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The von Koch bound for reduced residue classes

At a fixed modulus one constant works for every reduced class and every zero-free
exponent. The Dirichlet GRH from `Main` then gives the square-root error, including
the endpoint at every real cutoff at least two.
-/

public section

open Asymptotics Filter TauCeti DirichletCharacter

namespace Chebyshev

/-- Average the constants at the original level, with no loss in the exponent. -/
theorem exists_abs_psiAP_sub_le_of_zeroFreeRightOf (q : ℕ) [NeZero q] :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, 0 ≤ σ →
      (∀ χ : DirichletCharacter ℂ q, ZeroFreeRightOf σ χ.LFunction) →
      ∀ {a : ZMod q}, IsUnit a → ∀ {x : ℝ}, 2 ≤ x →
        |psiAP q a x - x / q.totient| ≤ C * x ^ σ * Real.log x ^ 2 := by
  classical
  choose C hC h using fun χ : DirichletCharacter ℂ q ↦
    χ.exists_norm_sum_mul_vonMangoldt_sub_le_of_zeroFreeRightOf
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : 0 < ∑ χ, C χ := Finset.sum_pos (fun χ _ ↦ hC χ) Finset.univ_nonempty
  refine ⟨(∑ χ, C χ) / q.totient, div_pos hc hφ, fun {σ} hσ hz {a} ha {x} hx ↦ ?_⟩
  refine (abs_psiAP_sub_div_totient_le_mean_char_error ha x).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ ↦ h χ hσ (hz χ) hx) hφ.le

/-- The square-root error is uniform over all reduced classes modulo a fixed positive `q`. -/
theorem exists_abs_psiAP_sub_le_sqrt_mul_log_sq (q : ℕ) [NeZero q] :
    ∃ C > (0 : ℝ), ∀ {a : ZMod q}, IsUnit a → ∀ {x : ℝ}, 2 ≤ x →
      |psiAP q a x - x / q.totient| ≤ C * √x * Real.log x ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_abs_psiAP_sub_le_of_zeroFreeRightOf q
  refine ⟨C, hC, fun {a} ha {x} hx ↦ ?_⟩
  have hg := dirichletGRH_all
  rw [grh_def] at hg
  rw [Real.sqrt_eq_rpow]
  exact h (by norm_num) (fun χ ↦ (dirichletGRH_iff_zeroFreeRightOf χ).mp
    (hg q χ)) ha hx

/-- The fixed-modulus prime-power estimate with any positive power loss. -/
theorem psiAP_isBigO_of_dirichletGRH {q : ℕ} [NeZero q]
    (h : ∀ χ : DirichletCharacter ℂ q, DirichletGRH χ)
    {a : ZMod q} (ha : IsUnit a) {ε : ℝ} (hε : 0 < ε) :
    (fun x ↦ psiAP q a x - x / q.totient) =O[atTop] (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  obtain ⟨C, _, hb⟩ := exists_abs_psiAP_sub_le_of_zeroFreeRightOf q
  have hs : (fun x ↦ psiAP q a x - x / q.totient) =O[atTop]
      (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.log x ^ 2) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have := two_pos.trans_le hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ 2), ← mul_assoc]
    exact hb (by norm_num) (fun χ ↦ (dirichletGRH_iff_zeroFreeRightOf χ).mp (h χ)) ha hx
  have hl := (isLittleO_log_rpow_rpow_atTop 2 hε).isBigO
  refine hs.trans (((isBigO_refl (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop).mul hl).congr' ?_ ?_)
  · filter_upwards with x
    rw [Real.rpow_two]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_add hx]

end Chebyshev
