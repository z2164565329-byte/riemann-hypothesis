-- The proof of the Riemann hypothesis in Main is Levent Alpöge's, with Claude.
module

public import Main
public import New.PrimeCounts

/-!
# The prime number theorem with von Koch's error term

Combine the Riemann hypothesis from `Main` with the sharp prime-power estimate and the
two Abel summation formulas. The bounds use ordinary real cutoffs and include prime powers
at the cutoff. The final result specializes to the usual count of primes up to an integer.
-/

public section

open Asymptotics Filter TauCeti
open scoped Chebyshev Nat.Prime

/-- A single constant for all three errors at every real cutoff at least two. -/
theorem exists_vonKoch_prime_error_bounds :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      |ψ x - x| ≤ C * √x * Real.log x ^ 2 ∧
      |θ x - x| ≤ C * √x * Real.log x ^ 2 ∧
      |(π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| ≤ C * √x * Real.log x := by
  obtain ⟨C, hC, h⟩ := exists_prime_error_bounds_of_zeroFreeRightOf
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact h le_rfl (riemannHypothesis_iff_zeroFreeRightOf.mp riemannHypothesis) hx

/-- The prime number theorem for the von Mangoldt sum. -/
theorem psi_sub_self_isBigO_sqrt_mul_log_sq :
    (fun x ↦ ψ x - x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) :=
  psi_sub_self_isBigO_sqrt_mul_log_sq_of_riemannHypothesis riemannHypothesis

/-- The prime number theorem with one logarithm per prime. -/
theorem theta_sub_self_isBigO_sqrt_mul_log_sq :
    (fun x ↦ θ x - x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x ^ 2) :=
  riemannHypothesis_iff_theta_sub_self_isBigO.mp riemannHypothesis

/-- The prime number theorem with the offset logarithmic integral. -/
theorem primeCounting_sub_logIntegral_isBigO_sqrt_mul_log :
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x) =O[atTop]
      (fun x : ℝ ↦ √x * Real.log x) :=
  primeCounting_sub_logIntegral_isBigO_of_riemannHypothesis riemannHypothesis

/-- The same bound with the unoffset logarithmic integral. -/
theorem primeCounting_sub_li_isBigO_sqrt_mul_log :
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - TauCeti.Real.li x) =O[atTop] (fun x : ℝ ↦ √x * Real.log x) :=
  riemannHypothesis_iff_primeCounting_sub_li_isBigO.mp riemannHypothesis

/-- The integer-cutoff form for Mathlib's inclusive prime count. -/
theorem Nat.primeCounting_sub_logIntegral_isBigO_sqrt_mul_log :
    (fun n : ℕ ↦ (π n : ℝ) - TauCeti.Real.logIntegral n) =O[atTop]
      (fun n ↦ √(n : ℝ) * Real.log n) := by
  simpa only [Function.comp_def, Nat.floor_natCast] using
    _root_.primeCounting_sub_logIntegral_isBigO_sqrt_mul_log.comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
