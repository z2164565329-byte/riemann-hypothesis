/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A triangularly weighted second moment for a finite Mellin sum

The triangular cutoff has a transform with quadratic decay. This allows
an estimate by the mass in unit intervals without any separation hypothesis
on the frequencies. The powers are allowed to jump at the origin.
-/

public section

namespace MellinMoment

open MeasureTheory Complex intervalIntegral
open scoped ComplexConjugate

private theorem one_shift_ne {a : ℂ} (ha : 0 ≤ a.re) : a + 1 ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [add_re, one_re, zero_re] at he
  linarith

private theorem ramp_split {a : ℂ} (ha : a.re = 0) (L x : ℝ) :
    ((L : ℂ) - x) * (x : ℂ) ^ a =
      (L : ℂ) * (x : ℂ) ^ a - (x : ℂ) ^ (a + 1) := by
  by_cases hx : x = 0
  · rw [hx, ofReal_zero, zero_cpow (one_shift_ne ha.ge), sub_zero, sub_zero]
  rw [sub_mul, cpow_add _ _ (ofReal_ne_zero.mpr hx), cpow_one, mul_comm (x : ℂ)]

private theorem ramp_integrable {a : ℂ} (ha : a.re = 0) (L : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ ((L : ℂ) - x) * (x : ℂ) ^ a) volume 0 L := by
  simp_rw [ramp_split ha]
  exact ((intervalIntegrable_cpow (r := a) (Or.inl ha.ge)).const_mul _).sub
    (intervalIntegrable_cpow (r := a + 1) (Or.inl (by simp [ha])))

private theorem ramp_integral {a : ℂ} (ha : a.re = 0) {L : ℝ} (hL : 0 < L) :
    (∫ x : ℝ in (0 : ℝ)..L, ((L : ℂ) - x) * (x : ℂ) ^ a) =
      (L : ℂ) ^ (a + 1 + 1) / ((a + 1) * (a + 1 + 1)) := by
  have ha₁ : 0 ≤ (a + 1).re := by simp [ha]
  have h₁ := one_shift_ne ha.ge
  have h₂ := one_shift_ne ha₁
  simp_rw [ramp_split ha]
  rw [intervalIntegral.integral_sub ((intervalIntegrable_cpow (r := a) (Or.inl ha.ge)).const_mul _)
    (intervalIntegrable_cpow (Or.inl ha₁)), intervalIntegral.integral_const_mul,
    integral_cpow (Or.inl (by linarith : -1 < a.re)),
    integral_cpow (Or.inl (by linarith : -1 < (a + 1).re)),
    ofReal_zero, zero_cpow h₁, zero_cpow h₂, sub_zero, sub_zero,
    cpow_add (a + 1) 1 (ofReal_ne_zero.mpr hL.ne'), cpow_one]
  field_simp
  ring

/-- The exact transform of the triangle gives quadratic decay. -/
theorem norm_ramp_integral_le {a : ℂ} (ha : a.re = 0) {L : ℝ} (hL : 0 < L) :
    ‖∫ x : ℝ in (0 : ℝ)..L, ((L : ℂ) - x) * (x : ℂ) ^ a‖ ≤
      L ^ 2 / (1 + a.im ^ 2) := by
  have e₁ : ‖a + 1‖ ^ 2 = 1 + a.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [ha, sq]
  have e₂ : ‖a + 1 + 1‖ ^ 2 = 4 + a.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [ha, sq]
    ring
  have h : ‖a + 1‖ ≤ ‖a + 1 + 1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith
  rw [ramp_integral ha hL, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hL,
    add_re, add_re, ha, zero_add, one_re, one_add_one_eq_two, Real.rpow_two]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  rw [← e₁, sq]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

variable {ι : Type*}

/-- A finite superposition of powers of a positive real variable. -/
@[expose] noncomputable def wave (S : Finset ι) (a c : ι → ℂ) (x : ℝ) : ℂ :=
  ∑ i ∈ S, c i * (x : ℂ) ^ a i

/-- Triangularly weighted energy on the interval from zero to `L`. -/
@[expose] noncomputable def energy (S : Finset ι) (a c : ι → ℂ) (L x : ℝ) : ℝ :=
  (L - x) * ‖wave S a c x‖ ^ 2

private noncomputable def term (a c : ι → ℂ) (L : ℝ) (i j : ι) (x : ℝ) : ℂ :=
  c i * conj (c j) * (((L : ℂ) - x) * (x : ℂ) ^ (a i + conj (a j)))

private theorem expand (S : Finset ι) (a c : ι → ℂ) (L : ℝ) {x : ℝ} (hx : 0 < x) :
    (energy S a c L x : ℂ) = ∑ i ∈ S, ∑ j ∈ S, term a c L i j x := by
  have hc (z : ℂ) : conj ((x : ℂ) ^ z) = (x : ℂ) ^ conj z := by
    have he : (x : ℂ).arg ≠ Real.pi := by
      rw [arg_ofReal_of_nonneg hx.le]
      exact Real.pi_ne_zero.symm
    rw [cpow_conj _ _ he, conj_ofReal]
  unfold energy
  rw [ofReal_mul, ofReal_sub, Complex.sq_norm, ← Complex.mul_conj]
  unfold wave
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul, hc, term, cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
  ring

private theorem term_int {a : ι → ℂ} (c : ι → ℂ) (L : ℝ) {i j : ι}
    (hi : (a i).re = 0) (hj : (a j).re = 0) :
    IntervalIntegrable (term a c L i j) volume 0 L := by
  exact (ramp_integrable (a := a i + conj (a j)) (by simp [hi, hj]) L).const_mul _

private theorem finite_int {S : Finset ι} {f : ι → ℝ → ℂ} {L : ℝ}
    (h : ∀ i ∈ S, IntervalIntegrable (f i) volume 0 L) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ S, f i x) volume 0 L := by
  rw [show (fun x ↦ ∑ i ∈ S, f i x) = ∑ i ∈ S, f i from funext fun x ↦
    (Finset.sum_apply x S f).symm]
  exact IntervalIntegrable.sum S h

private theorem row_int {a : ι → ℂ} {S : Finset ι} (ha : ∀ i ∈ S, (a i).re = 0)
    (c : ι → ℂ) (L : ℝ) {i : ι} (hi : i ∈ S) :
    IntervalIntegrable (fun x ↦ ∑ j ∈ S, term a c L i j x) volume 0 L := by
  exact finite_int (f := term a c L i)
    (fun j hj ↦ term_int c L (ha i hi) (ha j hj))

/-- The second moment is integrable, including at the endpoint zero. -/
theorem integrable_energy {a : ι → ℂ} {S : Finset ι} (ha : ∀ i ∈ S, (a i).re = 0)
    (c : ι → ℂ) {L : ℝ} (hL : 0 < L) :
    IntervalIntegrable (energy S a c L) volume 0 L := by
  have hi : IntervalIntegrable (fun x ↦ ∑ i ∈ S, ∑ j ∈ S, term a c L i j x) volume 0 L := by
    exact finite_int
      (f := fun i x ↦ ∑ j ∈ S, term a c L i j x) (fun _ h ↦ row_int ha c L h)
  have he : IntervalIntegrable (fun x ↦ (energy S a c L x : ℂ)) volume 0 L := by
    refine (intervalIntegrable_congr ?_).mpr hi
    rw [Set.uIoc_of_le hL.le]
    exact fun x hx ↦ expand S a c L hx.1
  exact ⟨he.1.re, he.2.re⟩

private theorem norm_term_le {a : ι → ℂ} (c : ι → ℂ) {L : ℝ} (hL : 0 < L)
    {i j : ι} (hi : (a i).re = 0) (hj : (a j).re = 0) :
    ‖∫ x in (0 : ℝ)..L, term a c L i j x‖ ≤
      L ^ 2 * (‖c i‖ * (‖c j‖ / (1 + ((a j).im - (a i).im) ^ 2))) := by
  unfold term
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_conj]
  have h := norm_ramp_integral_le (a := a i + conj (a j)) (by simp [hi, hj]) hL
  rw [add_im, conj_im, ← sub_eq_add_neg, ← neg_sub (a j).im, neg_sq] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖c i‖ * ‖c j‖)).trans_eq (by ring)

/-- The mean square is bounded by the pair sum with a Cauchy weight. -/
theorem integral_energy_le {a : ι → ℂ} {S : Finset ι}
    (ha : ∀ i ∈ S, (a i).re = 0) (c : ι → ℂ) {L : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..L, energy S a c L x) ≤
      L ^ 2 * ∑ i ∈ S, ‖c i‖ *
        ∑ j ∈ S, ‖c j‖ / (1 + ((a j).im - (a i).im) ^ 2) := by
  have h : (∫ x in (0 : ℝ)..L, (energy S a c L x : ℂ)) =
      ∫ x in (0 : ℝ)..L, ∑ i ∈ S, ∑ j ∈ S, term a c L i j x := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le hL.le]
    exact Filter.Eventually.of_forall (fun x hx ↦ expand S a c L hx.1)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← norm_real, ← intervalIntegral.integral_ofReal, h,
    intervalIntegral.integral_finsetSum (f := fun i x ↦ ∑ j ∈ S, term a c L i j x)
      (fun _ hi ↦ row_int ha c L hi), Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [intervalIntegral.integral_finsetSum (f := term a c L i)
    (fun j hj ↦ term_int c L (ha i hi) (ha j hj)), Finset.mul_sum, Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj ↦ norm_term_le c hL (ha i hi) (ha j hj))

end MellinMoment
