/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module


public import SquareCount

/-!
# A polylogarithmic exceptional set for Legendre's conjecture

Cover the indices from 1 to X by dyadic blocks and apply the square-interval
count in each. This bounds both the number of possible exceptions to
Legendre's conjecture and the number with a small positive prime count.
-/

public section

namespace PrimeSquares

open Real Finset Filter Asymptotics
open scoped Topology

/-- Indices of unusually sparse intervals among the first `X` squares. -/
@[expose] noncomputable def thinIndices (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter Thin

/-- Indices of possible failures of Legendre's conjecture. -/
@[expose] def emptyIndices (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n ↦ betweenSquares n = ∅

theorem empty_subset_thin (X : ℕ) : emptyIndices X ⊆ thinIndices X := by
  classical
  intro n hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  have hl := log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast (mem_Icc.mp hn).1)
  unfold thinIndices
  refine mem_filter.mpr ⟨hn, ?_⟩
  unfold Thin
  rw [he, card_empty, Nat.cast_zero]
  positivity

private noncomputable def block (X j : ℕ) :=
  (thinIndices X).filter fun n ↦ 2 ^ j ≤ n ∧ n < 2 * 2 ^ j

private theorem cover (X : ℕ) :
    thinIndices X ⊆ (range (Nat.log 2 X + 1)).biUnion (block X) := by
  classical
  intro n hn
  have hm := hn
  unfold thinIndices at hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hm).1
  refine mem_biUnion.mpr ⟨Nat.log 2 n, mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right hu)), mem_filter.mpr ⟨hn, Nat.pow_log_le_self 2 (by omega), ?_⟩⟩
  simpa only [pow_succ', Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

private theorem log_depth {X : ℕ} (hX : 1 ≤ X) (hl : 1 ≤ log X) :
    (↑(Nat.log 2 X + 1) : ℝ) ≤ (1 / log 2 + 1) * log X := by
  have hu : (2 : ℝ) ^ Nat.log 2 X ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have h := log_le_log (by positivity) hu
  rw [log_pow] at h
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, one_div, inv_mul_eq_div]
  exact add_le_add ((le_div_iff₀ (log_pos (by norm_num))).mpr h) hl

/-- There are at most `O(log³ X)` indices `1 ≤ n ≤ X` with at most
`n/(128 log n)` primes strictly between `n²` and `(n+1)²`, assuming RH. -/
theorem thin_log_cube_of_riemannHypothesis (h : RiemannHypothesis) :
    (fun X : ℕ ↦ (#(thinIndices X) : ℝ)) =O[atTop] fun X : ℕ ↦ log X ^ 3 := by
  classical
  obtain ⟨K, hK, hk⟩ := exists_thin_block_bound h
  let D := 1 / log 2 + 1
  have hd : 0 < D := by
    have := log_pos (by norm_num : (1 : ℝ) < 2)
    unfold D
    positivity
  refine IsBigO.of_bound (9 * D * K) ?_
  filter_upwards [eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually
    (tendsto_log_atTop.eventually (eventually_ge_atTop 1))] with X hX hl
  have hX' : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hp : 0 < (X : ℝ) := by linarith
  have hl₀ : 0 < log X := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hu := (card_le_card (cover X)).trans card_biUnion_le
  refine (Nat.cast_le (α := ℝ) |>.mpr hu).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ range (Nat.log 2 X + 1), K * (3 * log X) ^ 2 := by
      refine sum_le_sum fun j hj ↦ ?_
      have hx : 2 ^ j ≤ X := le_trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj)))
        (Nat.pow_log_le_self 2 (by omega))
      have ht : (↑(2 ^ j : ℕ) : ℝ) ≤ X := Nat.cast_le.mpr hx
      have h₁ : 1 ≤ (↑(2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have h₂ : 4 * (↑(2 ^ j : ℕ) : ℝ) ≤ X ^ 2 := by nlinarith
      have h₃ := log_le_log (by positivity) h₂
      rw [log_pow, Nat.cast_ofNat] at h₃
      refine (hk (N := 2 ^ j) Nat.one_le_two_pow ?_).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) hK.le)
      · intro n hn
        obtain ⟨ht, h₄, h₅⟩ := mem_filter.mp hn
        unfold thinIndices at ht
        exact ⟨h₄, h₅, (mem_filter.mp ht).2⟩
      · exact add_nonneg zero_le_one (log_nonneg (by linarith))
      · linarith
    _ ≤ D * log X * (K * (3 * log X) ^ 2) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (log_depth (by omega) hl) (by positivity)
    _ = _ := by ring

/-- Every prime-free square interval is included in the stronger count. -/
theorem empty_log_cube_of_riemannHypothesis (h : RiemannHypothesis) :
    (fun X : ℕ ↦ (#(emptyIndices X) : ℝ)) =O[atTop] fun X : ℕ ↦ log X ^ 3 := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (thin_log_cube_of_riemannHypothesis h)
  refine Eventually.of_forall fun X ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact Nat.cast_le.mpr (card_le_card (empty_subset_thin X))

/-- The exceptional proportion tends to zero, even against any positive power. -/
theorem thin_div_pow_of_riemannHypothesis (h : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ ↦ (#(thinIndices X) : ℝ) / X ^ ε) atTop (𝓝 0) := by
  have hl : (fun X : ℕ ↦ log X ^ 3) =o[atTop] fun X : ℕ ↦ (X : ℝ) ^ ε := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (3 : ℕ) hε).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  exact ((thin_log_cube_of_riemannHypothesis h).trans_isLittleO hl).tendsto_div_nhds_zero

end PrimeSquares
