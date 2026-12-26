module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses.HalfPlane
public import New.PrimeCountingError
public import New.VonKoch

/-!
# Prime counts under a zero-free half-plane over the rationals

A single constant controls all three counting functions for every exponent at least
one half. At one half, both forms of the logarithmic integral give equivalent criteria
for the Riemann hypothesis. All sums include the upper endpoint.
-/

public section

open Asymptotics Chebyshev Filter Set
open scoped Chebyshev Nat.Prime

namespace TauCeti

open LFunctions

/-- One absolute constant for the von Mangoldt, prime logarithm and prime count errors. -/
theorem exists_prime_error_bounds_of_zeroFreeRightOf :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, 1 / 2 ≤ σ → ZeroFreeRightOf σ riemannZeta →
      ∀ {x : ℝ}, 2 ≤ x →
        |ψ x - x| ≤ C * x ^ σ * Real.log x ^ 2 ∧
        |θ x - x| ≤ C * x ^ σ * Real.log x ^ 2 ∧
        |(π ⌊x⌋₊ : ℝ) - Real.logIntegral x| ≤ C * x ^ σ * Real.log x := by
  obtain ⟨C, hC, h⟩ := exists_abs_psi_sub_self_le_of_zeroFreeRightOf
  refine ⟨2 * C + 16, by positivity, fun {σ} hσ hz {x} hx ↦ ?_⟩
  have hψ : ∀ {t : ℝ}, 2 ≤ t → |ψ t - t| ≤ C * t ^ σ * Real.log t ^ 2 :=
    h (show 0 ≤ σ by linarith) hz
  have : 0 < x := two_pos.trans_le hx
  refine ⟨(hψ hx).trans ?_, (abs_theta_sub_self_le_of_abs_psi_sub_self_le hσ hx (hψ hx)).trans ?_,
    abs_primeCounting_sub_logIntegral_le_of_abs_psi_sub_self_le hσ hC.le hx
      (fun _ ht ↦ hψ ht.1)⟩
  all_goals gcongr <;> linarith

/-- The rational case of the prime ideal theorem with a power saving.
Both the constant and the threshold are independent of the half-plane. -/
theorem primePsi_primeCount_rat_of_zeroFreeRightOf :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, 1 / 2 ≤ σ → ZeroFreeRightOf σ (dedekindZetaC ℚ) →
      ∀ {x : ℝ}, 2 ≤ x →
        |primePsi ℚ univ x - x| ≤ C * x ^ σ * Real.log x ^ 2 ∧
        |primeCount ℚ univ x - Real.logIntegral x| ≤ C * x ^ σ * Real.log x := by
  obtain ⟨C, hC, h⟩ := exists_prime_error_bounds_of_zeroFreeRightOf
  refine ⟨C, hC, fun {σ} hσ hz {x} hx ↦ ?_⟩
  rw [primePsi_rat_univ, primeCount_rat_univ]
  have hh := h hσ (zeroFreeRightOf_dedekindZetaC_rat_iff.mp hz) hx
  exact ⟨hh.1, hh.2.2⟩

/-- The von Koch criterion with each prime weighted once by its logarithm. -/
theorem riemannHypothesis_iff_theta_sub_self_isBigO :
    RiemannHypothesis ↔ (fun x ↦ θ x - x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) :=
  riemannHypothesis_iff_psi_sub_self_isBigO.trans psi_sub_self_isBigO_iff_theta_sub_self

/-- **Von Koch's criterion** in terms of the ordinary prime count and the integral from two. -/
theorem riemannHypothesis_iff_primeCounting_sub_logIntegral_isBigO :
    RiemannHypothesis ↔
      (fun x ↦ (π ⌊x⌋₊ : ℝ) - Real.logIntegral x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) :=
  riemannHypothesis_iff_psi_sub_self_isBigO.trans
    psi_sub_self_isBigO_iff_primeCounting_sub_logIntegral

/-- The same criterion for the unoffset logarithmic integral. -/
theorem riemannHypothesis_iff_primeCounting_sub_li_isBigO :
    RiemannHypothesis ↔
      (fun x ↦ (π ⌊x⌋₊ : ℝ) - Real.li x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) :=
  riemannHypothesis_iff_primeCounting_sub_logIntegral_isBigO.trans
    primeCounting_sub_logIntegral_isBigO_iff_sub_li

/-- Von Koch's square-root estimate for the inclusive prime-power counting function. -/
theorem psi_sub_self_isBigO_sqrt_mul_log_sq_of_riemannHypothesis (h : RiemannHypothesis) :
    (fun x ↦ ψ x - x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) :=
  riemannHypothesis_iff_psi_sub_self_isBigO.mp h

/-- Von Koch's prime number theorem under RH. -/
theorem primeCounting_sub_logIntegral_isBigO_of_riemannHypothesis (h : RiemannHypothesis) :
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - Real.logIntegral x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) :=
  riemannHypothesis_iff_primeCounting_sub_logIntegral_isBigO.mp h

end TauCeti
