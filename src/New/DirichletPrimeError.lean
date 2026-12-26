/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import New.SharpTwistedSum
public import TauCeti.Analysis.Meromorphic.ZeroFree
import New.RieszIncrement
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Dirichlet
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroFree
import TauCeti.NumberTheory.Chebyshev.CharacterExpansion

/-!
# Sharp prime-power errors from zero-free half-planes for Dirichlet L-functions

For a fixed character the estimate holds with a single constant at every admissible
exponent. The unit increment of the first Riesz zero series needs a capped reciprocal
sum only up to the square of the cutoff. Use the local zero count there and the order
of the entire completion for the tail. At imprimitive levels the omitted Euler factors
cost just a logarithm per prime dividing the modulus.
-/

public section

open Complex Set
open scoped ArithmeticFunction

private theorem log_le_mul_rpow_log_sq {C σ x : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hx : 2 ≤ x) :
    C * Real.log x ≤ 2 * C * x ^ σ * Real.log x ^ 2 := by
  have hl := Real.one_half_le_log_of_two_le hx
  have hp := Real.one_le_rpow (one_lt_two.le.trans hx) hσ
  have hl₂ : Real.log x ≤ 2 * Real.log x ^ 2 := by nlinarith
  have hm := le_mul_of_one_le_left (sq_nonneg (Real.log x)) hp
  linarith [mul_le_mul_of_nonneg_left (hl₂.trans (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0 : ℝ) ≤ 2))) hC]

namespace TauCeti.PrimitiveDirichletCharacter

open LFunctions

private theorem log_level_sq_add_two_le {q : ℕ} [NeZero q] {x : ℝ} (hx : 2 ≤ x) :
    Real.log ((q : ℝ) * (x ^ 2 + 2)) ^ 2 ≤
      (2 * Real.log q + 3) ^ 2 * Real.log x ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le (n := q))
  have := two_pos.trans_le hx
  have hlarge : x ^ 2 + 2 ≤ x ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  have hs := Real.log_le_log (show 0 < x ^ 2 + 2 by positivity) hlarge
  rw [Real.log_pow, Nat.cast_ofNat] at hs
  have := Real.log_nonneg (one_lt_two.le.trans hx)
  have hq₀ := Real.log_nonneg hq
  have hl := Real.one_half_le_log_of_two_le hx
  rw [← mul_pow, Real.log_mul (by positivity) (by positivity)]
  have : 0 ≤ Real.log (x ^ 2 + 2) := Real.log_nonneg (by nlinarith)
  gcongr
  nlinarith

private theorem zeros_re_le (χ : PrimitiveDirichletCharacter) {σ : ℝ}
    (h : ZeroFreeRightOf σ χ.character.LFunction) {z : ℂ}
    (hz : (dirichletData χ.character χ.isPrimitive).entireCompletion z = 0) :
    z.re ≤ σ := by
  have hs := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hz
  have hL := (dirichletData_entireCompletion_eq_zero_iff χ.character χ.isPrimitive hs.1).mp hz
  have hne : z ≠ 1 := fun h' ↦ hs.2.ne (by rw [h', one_re])
  have hpos := χ.character.meromorphicOrderAt_LFunction_pos_iff.mpr ⟨hL, .inl hne⟩
  exact not_lt.mp fun hr ↦ ((zeroFreeRightOf_iff.mp h) z hr).not_gt hpos

private theorem exists_zero_sum_bound (χ : PrimitiveDirichletCharacter) :
    let F := (dirichletData χ.character χ.isPrimitive).entireCompletion
    ∃ A ≥ (0 : ℝ), ∀ {x : ℝ}, 2 ≤ x → ∀ S : Finset ℂ,
      (∀ z ∈ S, F z = 0 ∧ ‖z‖ ≤ x ^ 2) →
        ∑ z ∈ S, (MeromorphicOn.divisor F univ z).toNat * min 1 ‖z‖⁻¹ ≤
          A * Real.log x ^ 2 := by
  intro F
  obtain ⟨C, hC, hcount⟩ := exists_sum_analyticOrderNatAt_LFunction_mul_min_inv_norm_le
  let q := (χ.level : ℕ)
  refine ⟨C * (2 * Real.log q + 3) ^ 2, by positivity, fun {x} hx S hS ↦ ?_⟩
  have hs (z) (hz : z ∈ S) := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero
    χ.character χ.isPrimitive (hS z hz).1
  have h := hcount χ.character χ.isPrimitive (x ^ 2) S fun z hz ↦
    ⟨Ioo_subset_Icc_self (hs z hz), (abs_im_le_norm _).trans (hS z hz).2⟩
  refine le_trans (Finset.sum_le_sum fun z hz ↦ le_of_eq ?_) (h.trans ?_)
  · dsimp only [F]
    rw [toNat_divisor_dirichletData_entireCompletion_eq_analyticOrderNatAt
      χ.character χ.isPrimitive (hs z hz).1]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_level_sq_add_two_le (q := χ.level) hx) hC.le

private theorem exists_zero_step_bound (χ : PrimitiveDirichletCharacter) :
    let Z := rieszZeroSeries (dirichletData χ.character χ.isPrimitive).entireCompletion
    ∃ C ≥ (0 : ℝ), ∀ {σ : ℝ}, ZeroFreeRightOf σ χ.character.LFunction →
      ∀ {x : ℝ}, 2 ≤ x →
        x * ‖Z (x + 1) - Z x‖ + ‖Z x‖ ≤ C * x ^ σ * Real.log x ^ 2 := by
  intro Z
  let F := (dirichletData χ.character χ.isPrimitive).entireCompletion
  let B := ∑' z : (MeromorphicOn.divisor F univ).support,
    ‖((MeromorphicOn.divisor F univ z).toNat : ℂ) / (z * (1 - z))‖
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  have ho := dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive
  have hf := (dirichletData_hasMeromorphicContinuation χ.character
    χ.isPrimitive).differentiable_entireCompletion
  obtain ⟨A, hA, hcount⟩ := exists_zero_sum_bound χ
  obtain ⟨D, hD, hd⟩ := ho.exists_norm_rieszZeroSeries_sub_le hf (fun _ hz ↦
    (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hz).2.le)
  refine ⟨4 * (D + B) + 2 * A, by positivity, fun {σ} hz {x} hx ↦ ?_⟩
  have hr : ∀ z, F z = 0 → z.re ≤ σ := fun _ h ↦ zeros_re_le χ hz h
  have hzero : ‖Z x‖ ≤ B * x ^ σ :=
    ho.norm_rieszZeroSeries_le hf (by norm_num) hr (one_lt_two.le.trans hx)
  refine (add_le_add (hd hr hx (hcount hx)) hzero).trans ?_
  have hl : 1 ≤ 4 * Real.log x ^ 2 := by nlinarith [Real.one_half_le_log_of_two_le hx]
  have hp := Real.rpow_nonneg (two_pos.trans_le hx).le σ
  linarith [mul_le_mul_of_nonneg_left hl (mul_nonneg (add_nonneg hD hB) hp)]

open Classical in
/-- For a fixed primitive character, a zero-free right half-plane implies the sharp
prime-power estimate with a constant independent of the boundary exponent. -/
theorem exists_norm_sum_mul_vonMangoldt_sub_le_of_zeroFreeRightOf
    (χ : PrimitiveDirichletCharacter) :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, 0 ≤ σ → ZeroFreeRightOf σ χ.character.LFunction →
      ∀ {x : ℝ}, 2 ≤ x →
        ‖(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, χ.character k * (Λ k : ℂ)) -
          (if χ = 1 then (x : ℂ) else 0)‖ ≤ C * x ^ σ * Real.log x ^ 2 := by
  obtain ⟨C, hC, hsharp⟩ := exists_norm_sum_mul_vonMangoldt_sub_le_rieszZeroSeries χ
  obtain ⟨D, hD, hzero⟩ := exists_zero_step_bound χ
  refine ⟨D + 2 * C, by positivity, fun {σ} hσ hz {x} hx ↦ ?_⟩
  have hn : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    have hn' : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    exact_mod_cast hn'
  have hnx := Nat.floor_le (two_pos.trans_le hx).le
  refine (hsharp hx).trans ((add_le_add_left (hzero hz hn) _).trans ?_)
  have hd : D * (⌊x⌋₊ : ℝ) ^ σ * Real.log ⌊x⌋₊ ^ 2 ≤ D * x ^ σ * Real.log x ^ 2 := by
    have : 0 < (⌊x⌋₊ : ℝ) := two_pos.trans_le hn
    have : 0 ≤ Real.log ⌊x⌋₊ := Real.log_nonneg (one_lt_two.le.trans hn)
    gcongr
  linarith [log_le_mul_rpow_log_sq hC.le hσ hx]

end TauCeti.PrimitiveDirichletCharacter

namespace DirichletCharacter

open TauCeti

open Classical in
/-- Passing to the primitive character costs only a logarithm for each prime dividing
the level. In particular the implied constant remains uniform in the exponent. -/
theorem exists_norm_sum_mul_vonMangoldt_sub_le_of_zeroFreeRightOf
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, 0 ≤ σ → ZeroFreeRightOf σ χ.LFunction →
      ∀ {x : ℝ}, 2 ≤ x →
        ‖(∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, χ k * (Λ k : ℂ)) -
          (if χ = 1 then (x : ℂ) else 0)‖ ≤ C * x ^ σ * Real.log x ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    PrimitiveDirichletCharacter.exists_norm_sum_mul_vonMangoldt_sub_le_of_zeroFreeRightOf
      (PrimitiveDirichletCharacter.of χ)
  refine ⟨C + 2 * q.primeFactors.card, by positivity, fun {σ} hσ hz {x} hx ↦ ?_⟩
  have hprim : ZeroFreeRightOf σ (PrimitiveDirichletCharacter.of χ).character.LFunction := by
    refine ((PrimitiveDirichletCharacter.of χ).character.zeroFreeRightOf_LFunction_changeLevel_iff
      (PrimitiveDirichletCharacter.level_of_dvd χ) hσ).mp ?_
    rw [PrimitiveDirichletCharacter.changeLevel_character_of]
    exact hz
  have hmain := h hσ hprim hx
  simp only [PrimitiveDirichletCharacter.character_of_apply_natCast,
    PrimitiveDirichletCharacter.of_eq_one_iff] at hmain
  have hlocal := χ.primitiveCharacter.norm_sum_mul_vonMangoldt_changeLevel_sub_le
    χ.conductor_dvd_level x
  rw [χ.changeLevel_primitiveCharacter, max_eq_left (one_lt_two.le.trans hx)] at hlocal
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ.primitiveCharacter n * (Λ n : ℂ)) _).trans
      ((add_le_add hlocal hmain).trans ?_)
  linarith [log_le_mul_rpow_log_sq (Nat.cast_nonneg (α := ℝ) q.primeFactors.card) hσ hx]

end DirichletCharacter
