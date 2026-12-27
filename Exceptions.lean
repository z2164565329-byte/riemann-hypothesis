/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import HardyLittlewood

/-!
# Counting exceptions, including ties

The single-log interval estimate gives an upper bound even if equality
is counted as an exception. The finitely many small starting points also fit
inside the same rectangle once the endpoint is large.
-/

public section

open Filter Asymptotics Finset
open scoped Nat.Prime

namespace Erdos855

/-- Count failures of strict subadditivity, including equality. -/
@[expose] def weakPairs (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 2 X) ×ˢ (Icc 2 X)).filter fun p ↦ p.2 ≤ p.1 ∧ π p.1 + π p.2 ≤ π (p.1 + p.2)

/-- Exactly the exceptions in the second RH variant of problem 855. -/
@[expose] def exceptions (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 2 X) ×ˢ (Icc 2 X)).filter fun p ↦ p.2 ≤ p.1 ∧ π p.1 + π p.2 < π (p.1 + p.2)

theorem exceptions_subset (X : ℕ) : exceptions X ⊆ weakPairs X := by
  intro p hp
  obtain ⟨h, h₁, h₂⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h, h₁, h₂.le⟩

private theorem eventually_rectangle (h : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, weakPairs X ⊆
      (Icc 1 X) ×ˢ (Icc 1 ⌊3 / 2 * Real.sqrt X * Real.log X⌋₊) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (strict_of_riemannHypothesis h)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (N : ℝ)))] with X hX
  rintro ⟨x, y⟩ hp
  obtain ⟨hpp, hyx, hπ⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hpp
  obtain ⟨hx, hxX⟩ := mem_Icc.mp hx
  obtain ⟨hy, -⟩ := mem_Icc.mp hy
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hxX⟩,
    mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩⟩
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hxx : (x : ℝ) ≤ X := Nat.cast_le.mpr hxX
  have hx₀ := zero_lt_one.trans_le hx'
  have hl := Real.log_nonneg hx'
  by_cases hn : N ≤ x
  · have hlt : (y : ℝ) < 3 / 2 * Real.sqrt x * Real.log x :=
      lt_of_not_ge fun hw ↦ hπ.not_gt (hN x hn y hw hyx)
    refine hlt.le.trans ?_
    gcongr
  · have hyN : (y : ℝ) ≤ N := Nat.cast_le.mpr (by omega)
    have hs : 1 ≤ Real.sqrt (X : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith)
    refine (hyN.trans hX).trans ?_
    exact le_mul_of_one_le_left ((Nat.cast_nonneg N).trans hX) (by linarith)

/-- A bound with an explicit coefficient, also counting ties. -/
theorem weakPairs_le_of_riemannHypothesis (h : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, (#(weakPairs X) : ℝ) ≤
      3 / 2 * ((X : ℝ) ^ (3 / 2 : ℝ) * Real.log X) := by
  filter_upwards [eventually_rectangle h, eventually_ge_atTop 1] with X hX hx
  have hl := Real.log_nonneg (show 1 ≤ (X : ℝ) by exact_mod_cast hx)
  have ha := card_le_card hX
  rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at ha
  refine (Nat.cast_le (α := ℝ) |>.mpr ha).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity :
    0 ≤ 3 / 2 * Real.sqrt X * Real.log X)) (Nat.cast_nonneg X)).trans_eq ?_
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by positivity : 0 < (X : ℝ)), Real.rpow_one, ← Real.sqrt_eq_rpow]
  ring

/-- The exceptional set has a single log in the bound, even allowing ties. -/
theorem weakPairs_isBigO_of_riemannHypothesis (h : RiemannHypothesis) :
    (fun X : ℕ ↦ (#(weakPairs X) : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X := by
  refine IsBigO.of_bound (3 / 2) ?_
  filter_upwards [weakPairs_le_of_riemannHypothesis h] with X hx
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (#(weakPairs X) : ℝ))]
  exact hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

/-- The single-log estimate for the usual exceptional set. -/
theorem exceptions_isBigO_of_riemannHypothesis (h : RiemannHypothesis) :
    (fun X : ℕ ↦ (#(exceptions X) : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (3 / 2 : ℝ) * Real.log X := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (weakPairs_isBigO_of_riemannHypothesis h)
  refine Eventually.of_forall fun X ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact Nat.cast_le.mpr (card_le_card (exceptions_subset _))

end Erdos855
