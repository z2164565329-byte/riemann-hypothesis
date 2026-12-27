/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Exceptions
public import AnomalyCount
import all HardyLittlewood

/-!
# Almost linear growth of the exceptional set in Erdős 855

Counting ties as well, all pairs except for a strip of bounded second
coordinate give a large positive fluctuation of the von Mangoldt sum.
We split the ratios of the two coordinates into geometric bands,
then apply the same mean-square bound to each band.
-/

public section

namespace Erdos855

open Real Filter Asymptotics Finset TauCeti
open scoped Nat.Prime Chebyshev

private noncomputable def scale (j : ℕ) : ℝ := 1 / 100 / (6 / 5 : ℝ) ^ j

private noncomputable def depth (X : ℕ) := ⌊log X / log (6 / 5)⌋₊ + 1

private theorem scale_mem (j : ℕ) : 0 < scale j ∧ scale j ≤ 1 / 100 := by
  unfold scale
  exact ⟨by positivity, div_le_self (by norm_num) (one_le_pow₀ (by norm_num))⟩

private theorem scale_cover {x y : ℝ} {X : ℕ} (hy : 128 ≤ y) (hx : x ≤ X)
    (hxy : y ≤ 6 / 100 * x) :
    ∃ j ∈ range (depth X), 5 * scale j * x ≤ y ∧ y ≤ 6 * scale j * x := by
  have hp : 0 < y := by linarith
  have hx₀ : 0 < x := by linarith
  let u := 6 / 100 * x / y
  have hu : 1 ≤ u := (one_le_div hp).mpr hxy
  have hu₀ := zero_lt_one.trans_le hu
  have huX : u ≤ X := (div_le_self (by positivity : 0 ≤ 6 / 100 * x)
    (show 1 ≤ y by linarith)).trans (by linarith)
  let j := ⌊log u / log (6 / 5)⌋₊
  have hl : 0 < log (6 / 5) := log_pos (by norm_num)
  have h₀ : (6 / 5 : ℝ) ^ j ≤ u := by
    rw [← log_le_log_iff (by positivity) hu₀, log_pow]
    exact (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (log_nonneg hu) hl.le))
  have h₁ : u < (6 / 5 : ℝ) ^ (j + 1) := by
    rw [← log_lt_log_iff hu₀ (by positivity), log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  refine ⟨j, mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (log_le_log hu₀ huX) hl.le))), ?_, ?_⟩
  · rw [pow_succ] at h₁
    have hh := (div_lt_iff₀ hp).mp h₁
    unfold scale
    field_simp
    linarith only [hh]
  · have hh := (le_div_iff₀ hp).mp h₀
    unfold scale
    field_simp
    linarith only [hh]

private theorem excess_mass {x y : ℕ} (hx : 0 < (x : ℝ)) (hy : 128 ≤ (y : ℝ))
    (hu : (y : ℝ) ≤ (x : ℝ) ^ (501 / 1000 : ℝ))
    (hp : y + (y : ℝ) / (8 * log y) ≤ π y * log y)
    (hπ : π x + π y ≤ π (x + y)) :
    19 / 10 * (y : ℝ) ≤ ψ ((x : ℝ) + y) - ψ x := by
  have hy₀ : 0 < (y : ℝ) := by linarith
  have hl := log_pos (show 1 < (y : ℝ) by linarith)
  have hb := log_le_log hy₀ hu
  rw [log_rpow hx] at hb
  have ht : 19 / 10 * log y ≤ log x := by linarith
  have hc := Chebyshev.primeCounting_sub_mul_log_le_psi_sub hx
    (show (x : ℝ) ≤ x + (y : ℝ) by linarith)
  rw [← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, Nat.cast_add] at hc
  refine le_trans ?_ hc
  have hw : (π y : ℝ) ≤ (π (x + y) : ℝ) - π x :=
    le_sub_iff_add_le'.mpr (by exact_mod_cast hπ)
  have hx' : 0 ≤ log x := by linarith
  linarith only [hp, div_nonneg hy₀.le (by positivity : 0 ≤ 8 * log y),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (π y) : 0 ≤ (π y : ℝ)),
    mul_le_mul_of_nonneg_right hw hx']

private theorem excess_cutoff (h : RiemannHypothesis) :
    ∃ Y : ℕ, ∀ {x y : ℕ}, Y ≤ y → y ≤ x → π x + π y ≤ π (x + y) →
      128 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 6 / 100 * x ∧
        19 / 10 * (y : ℝ) ≤ ψ ((x : ℝ) + y) - ψ x := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ((strict_of_riemannHypothesis h).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_split.and
      (Chebyshev.eventually_primeCounting_mul_log_lower.and
        ((eventually_ge_atTop 128).and (tendsto_log_atTop.eventually (eventually_ge_atTop 1)))))))
  refine ⟨Y, fun {x y} hy hyx hπ ↦ ?_⟩
  obtain ⟨hs, ⟨h₁, h₂⟩, -, hx, hl⟩ := hY x (hy.trans hyx)
  obtain ⟨-, -, hp, hy', -⟩ := hY y hy
  rw [Nat.floor_natCast] at hp
  have hx₀ : 0 < (x : ℝ) := by linarith
  have hlt : (y : ℝ) < 3 / 2 * √x * log x :=
    lt_of_not_ge fun hw ↦ hπ.not_gt (hs y hw hyx)
  have hu : (y : ℝ) ≤ (x : ℝ) ^ (501 / 1000 : ℝ) := by
    have hw : log x ≤ log x ^ 4 := le_self_pow₀ hl (by decide)
    linarith only [hlt, h₁, mul_le_mul_of_nonneg_left hw (sqrt_nonneg (x : ℝ)),
      mul_nonneg (sqrt_nonneg (x : ℝ)) (zero_le_one.trans hl)]
  exact ⟨hy', by linarith [(div_le_iff₀ hx₀).mp h₂], excess_mass hx₀ hy' hu hp hπ⟩

private noncomputable def band (X j : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (weakPairs X).filter (fun p ↦ Excess (scale j) p.1 p.2)

private theorem covering (h : RiemannHypothesis) :
    ∃ Y : ℕ, ∀ X : ℕ, weakPairs X ⊆ ((Icc 1 X) ×ˢ (Icc 1 Y)) ∪
      (range (depth X)).biUnion (band X) := by
  classical
  obtain ⟨Y, hY⟩ := excess_cutoff h
  refine ⟨Y, fun X ↦ ?_⟩
  rintro ⟨x, y⟩ hp
  obtain ⟨hpp, hyx, hπ⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hpp
  obtain ⟨hx, hxX⟩ := mem_Icc.mp hx
  obtain ⟨hy, -⟩ := mem_Icc.mp hy
  change 2 ≤ x at hx
  change 2 ≤ y at hy
  rcases le_total y Y with hsmall | hlarge
  · exact mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hxX⟩,
      mem_Icc.mpr ⟨by omega, hsmall⟩⟩)
  obtain ⟨h₁, h₂, h₃⟩ := hY hlarge hyx hπ
  obtain ⟨j, hj, hl, hu⟩ := scale_cover h₁ (Nat.cast_le.mpr hxX) h₂
  refine mem_union_right _ (mem_biUnion.mpr ⟨j, hj, ?_⟩)
  unfold band
  exact mem_filter.mpr ⟨hp, h₁, Nat.cast_le.mpr hyx, hl, hu, h₃⟩

private theorem depth_le {X : ℕ} (hl : 1 ≤ log X) :
    (depth X : ℝ) ≤ (1 / log (6 / 5) + 1) * log X := by
  have h := log_pos (by norm_num : (1 : ℝ) < 6 / 5)
  unfold depth
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, one_div, inv_mul_eq_div]
  exact add_le_add (Nat.floor_le (div_nonneg (zero_le_one.trans hl) h.le)) hl

private theorem card_estimate (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∃ Y : ℕ, ∀ X : ℕ, 1 ≤ X →
      (#(weakPairs X) : ℝ) ≤ X * (Y : ℝ) +
        depth X * (C * X * (1 + log X) ^ 2) := by
  classical
  obtain ⟨C, hC, hc⟩ := exists_excess_card_le h
  obtain ⟨Y, hY⟩ := covering h
  refine ⟨C, hC, Y, fun X hX ↦ ?_⟩
  have hu := (card_le_card (hY X)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at hu
  refine (Nat.cast_le (α := ℝ) |>.mpr hu).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _j ∈ range (depth X), C * X * (1 + log X) ^ 2 := by
      refine sum_le_sum fun j _ ↦ hc hX (scale_mem j).1 (scale_mem j).2 _ ?_
      intro p hp
      unfold band at hp
      obtain ⟨hw, he⟩ := mem_filter.mp hp
      exact ⟨(mem_Icc.mp (mem_product.mp (mem_filter.mp hw).1).1).2, he⟩
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Up to a constant, the number of weak exceptions is at most the side
length of the box times the cube of its logarithm, even counting ties. -/
theorem weakPairs_log_cube_of_riemannHypothesis (h : RiemannHypothesis) :
    (fun X : ℕ ↦ (#(weakPairs X) : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) * log X ^ 3 := by
  obtain ⟨C, hC, Y, hc⟩ := card_estimate h
  let D := 1 / log (6 / 5) + 1
  have hd : 0 < D := by
    have := log_pos (by norm_num : (1 : ℝ) < 6 / 5)
    unfold D
    positivity
  refine IsBigO.of_bound (Y + 4 * D * C) ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (tendsto_log_atTop.eventually (eventually_ge_atTop 1))] with X hX hl
  have hl₀ : 0 < log X := zero_lt_one.trans_le hl
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine (hc X hX).trans ?_
  have hu := pow_le_pow_left₀ (by positivity) (show 1 + log X ≤ 2 * log X by linarith) 2
  calc
    _ ≤ X * (Y : ℝ) * log X ^ 3 + D * log X * (C * X * (2 * log X) ^ 2) := by
      apply add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
      exact mul_le_mul (depth_le hl) (mul_le_mul_of_nonneg_left hu (by positivity))
        (by positivity) (by change 0 ≤ D * log X; positivity)
    _ = _ := by ring

/-- The near-linear bound for the strict counterexamples in the original
formulation of the second Hardy–Littlewood conjecture. -/
theorem exceptions_log_cube_of_riemannHypothesis (h : RiemannHypothesis) :
    (fun X : ℕ ↦ (#(exceptions X) : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) * log X ^ 3 := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (weakPairs_log_cube_of_riemannHypothesis h)
  refine Eventually.of_forall fun X ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact Nat.cast_le.mpr (card_le_card (exceptions_subset _))

end Erdos855
