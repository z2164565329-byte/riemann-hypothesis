/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module


public import SquareWindow

/-!
# Counting the thin intervals

At relative scale `1/(32 N)`, a thin interval in a dyadic block either
contributes at least `N³/2` to the integrated majorant or contains at least
`N/16` of the excess mass from higher prime powers. These costs telescope.
-/

public section

namespace PrimeSquares

open Real Finset MeasureTheory TauCeti
open scoped Chebyshev

private theorem cost {F : ℝ → ℝ} {N n X : ℝ}
    (hN : 32 ≤ N) (hn : N ≤ n) (hn' : n ≤ 2 * N) (hx : (n + 1) ^ 2 ≤ X)
    (hi : IntervalIntegrable F volume (n ^ 2) ((n + 1) ^ 2))
    (hf : ∀ z ≤ X, 0 ≤ F z) (ha : ∀ z ≤ X, Anomaly (1 / (32 * N)) z → z ≤ F z)
    (hs : ψ ((n + 1) ^ 2) - ψ (n ^ 2) ≤ N / 8) :
    N ^ 3 / 2 ≤ ∫ z in n ^ 2..(n + 1) ^ 2, F z := by
  have hl : n ^ 2 ≤ n ^ 2 + N / 2 := by linarith
  have hu : n ^ 2 + N / 2 ≤ (n + 1) ^ 2 := by nlinarith
  have hi' : IntervalIntegrable F volume (n ^ 2) (n ^ 2 + N / 2) := by
    refine hi.mono_set ?_
    rw [Set.uIcc_of_le (hl.trans hu)]
    exact Set.uIcc_subset_Icc ⟨le_rfl, hl.trans hu⟩ ⟨hl, hu⟩
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hl hu (f := F) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact hf z (hz.2.trans hx)) hi)
  refine le_trans ?_ (intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (c := N ^ 2)) hi' ?_)
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  · intro z hz
    have h := anomaly_of_small_mass hN hn hn' hz.1 hz.2 hs
    exact le_trans (by nlinarith [hz.1]) (ha z (hz.2.trans (hu.trans hx)) h)

private theorem one_interval {F : ℝ → ℝ} {N n : ℕ} {X : ℝ}
    (hN : 32 ≤ N) (hn : N ≤ n) (hn' : n < 2 * N) (hx : ((n : ℝ) + 1) ^ 2 ≤ X)
    (hi : IntervalIntegrable F volume ((n : ℝ) ^ 2) (((n : ℝ) + 1) ^ 2))
    (hf : ∀ z ≤ X, 0 ≤ F z) (ha : ∀ z ≤ X, Anomaly (1 / (32 * N)) z → z ≤ F z)
    (ht : Thin n) :
    (N : ℝ) ^ 3 / 2 ≤ (∫ z in (n : ℝ) ^ 2..((n : ℝ) + 1) ^ 2, F z) +
      8 * N ^ 2 * (extra (n + 1) - extra n) := by
  have hN' : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hn₂ : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn'.le
  by_cases hs : ψ (((n : ℝ) + 1) ^ 2) - ψ ((n : ℝ) ^ 2) ≤ (N : ℝ) / 8
  · exact le_add_of_le_of_nonneg (cost hN' (Nat.cast_le.mpr hn) hn₂ hx hi hf ha hs)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (extra_mono (Nat.le_succ _))))
  have ht' := theta_short_of_thin (by omega : 2 ≤ n) ht
  have he : (N : ℝ) / 16 ≤ extra (n + 1) - extra n := by
    unfold extra
    rw [Nat.cast_add_one]
    linarith
  have hpos : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by gcongr; linarith
  apply le_add_of_nonneg_of_le
  · exact intervalIntegral.integral_nonneg hpos fun z hz ↦ hf z (hz.2.trans hx)
  · linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (N : ℝ))]

private theorem block_cost {F : ℝ → ℝ} {N : ℕ} {V : Finset ℕ}
    (hN : 32 ≤ N) (hv : ∀ n ∈ V, N ≤ n ∧ n < 2 * N ∧ Thin n)
    (hi : IntervalIntegrable F volume 0 ((↑(2 * N) : ℝ) ^ 2))
    (hf : ∀ z ≤ (↑(2 * N) : ℝ) ^ 2, 0 ≤ F z)
    (ha : ∀ z ≤ (↑(2 * N) : ℝ) ^ 2, Anomaly (1 / (32 * N)) z → z ≤ F z) :
    (#V : ℝ) * (N ^ 3 / 2) ≤ (∫ z in (0 : ℝ)..(↑(2 * N) : ℝ) ^ 2, F z) +
      8 * N ^ 2 * extra (2 * N) := by
  let t (j : ℕ) := (j : ℝ) ^ 2
  have hm : Monotone t := fun i j hij ↦ by unfold t; gcongr
  have hX (j : ℕ) (hj : j ≤ 2 * N) : t j ∈ Set.Icc (0 : ℝ) (t (2 * N)) :=
    ⟨sq_nonneg _, hm hj⟩
  have hint (j : ℕ) (hj : j < 2 * N) : IntervalIntegrable F volume (t j) (t (j + 1)) := by
    refine hi.mono_set ?_
    rw [Set.uIcc_of_le (sq_nonneg _)]
    exact Set.uIcc_subset_Icc (hX j hj.le) (hX _ hj)
  let f (j : ℕ) := (∫ z in t j..t (j + 1), F z) + 8 * N ^ 2 * (extra (j + 1) - extra j)
  have h₁ : (#V : ℝ) * (N ^ 3 / 2) ≤ ∑ j ∈ V, f j := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj ↦ ?_
    obtain ⟨h, h', ht⟩ := hv j hj
    have hI := hint j h'
    have hx := (hX _ h').2
    unfold f t
    unfold t at hI hx
    rw [Nat.cast_add_one] at hI hx ⊢
    exact one_interval hN h h' hx hI hf ha ht
  have h₂ : V ⊆ range (2 * N) := fun j hj ↦ mem_range.mpr (hv j hj).2.1
  refine h₁.trans ((sum_le_sum_of_subset_of_nonneg h₂ ?_).trans ?_)
  · intro j hj _
    have h := (hX _ (mem_range.mp hj)).2
    exact add_nonneg (intervalIntegral.integral_nonneg (hm (Nat.le_succ j))
      fun z hz ↦ hf z (hz.2.trans h))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (extra_mono (Nat.le_succ _))))
  · unfold f
    rw [sum_add_distrib, ← mul_sum, sum_range_sub,
      intervalIntegral.sum_integral_adjacent_intervals hint,
      show t 0 = 0 from by simp [t]]
    have h₀ : 0 ≤ extra 0 := sub_nonneg.mpr (Chebyshev.theta_le_psi _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ h₀) (by positivity))


/-- The constant is independent of both the block and its chosen subset. -/
theorem exists_thin_block_bound (h : RiemannHypothesis) :
    ∃ K > (0 : ℝ), ∀ {N : ℕ} {V : Finset ℕ}, 1 ≤ N →
      (∀ n ∈ V, N ≤ n ∧ n < 2 * N ∧ Thin n) →
      (#V : ℝ) ≤ K * (1 + log (4 * N)) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := exists_anomaly_majorant h
  obtain ⟨A, hA⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨64 + 256 * C + 32 * |A|, by positivity, fun {N V} hN hv ↦ ?_⟩
  have h₀ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : (1 : ℝ) ≤ (1 + log (4 * N)) ^ 2 := one_le_pow₀
    (le_add_of_nonneg_right (log_nonneg (by linarith)))
  by_cases hn : 32 ≤ N
  · have hp : 0 < (N : ℝ) := by linarith
    let d := 1 / (32 * (N : ℝ))
    let X := (↑(2 * N) : ℝ) ^ 2
    have hd : d ≤ 1 / 16 := by unfold d; rw [div_le_iff₀ (by positivity)]; linarith
    have ht : 1 / (8 * d) = 4 * N := by unfold d; field_simp; norm_num
    have hx : X / d = 128 * N ^ 3 := by unfold X d; push_cast; field_simp; ring
    obtain ⟨F, hi, hf, ha, hu⟩ := hc (show 0 < X by unfold X; positivity)
      (by unfold d; positivity : 0 < d) hd
    rw [ht, hx] at hu
    have he : extra (2 * N) ≤ |A| * (2 * N) := by
      unfold extra
      refine (hA _).trans ?_
      rw [Real.sqrt_sq (Nat.cast_nonneg _)]
      push_cast
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hb := block_cost hn hv hi hf ha
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 8 * (N : ℝ) ^ 2 by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < (N : ℝ) ^ 3 / 2 by positivity)
    refine hb.trans ((add_le_add hu he').trans ?_)
    have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ |A| * N ^ 3 by positivity)
    linarith only [h₁', mul_nonneg (pow_nonneg hp.le 3) (sq_nonneg (1 + log (4 * N)))]
  · have hsub : V ⊆ range (2 * N) := fun j hj ↦ mem_range.mpr (hv j hj).2.1
    have hv' : #V ≤ 64 := (card_le_card hsub).trans (by rw [card_range]; omega)
    exact (Nat.cast_le.mpr hv').trans (by
      push_cast
      exact le_trans (by linarith [abs_nonneg A] : (64 : ℝ) ≤ 64 + 256 * C + 32 * |A|)
        (le_mul_of_one_le_right (by positivity) h₁))

end PrimeSquares
