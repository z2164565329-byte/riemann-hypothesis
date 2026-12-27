/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import ShortMeanSquare

/-!
# Counting large positive excursions at a fixed ratio

Suppose the von Mangoldt mass in `(x, x+y]` is at least `1.9 y`.
For `5 d x ≤ y ≤ 6 d x`, every point of the interval
`[(x-1)/(1+d), x/(1+d)]` detects this excess. Consecutive such
intervals have disjoint interiors. The number of possible lengths at
each starting point is at most `6 d x`, exactly the factor needed to
cancel the inverse relative width in the integrated bound.
-/

public section

namespace TauCeti

open Real Finset MeasureTheory
open scoped Chebyshev

/-- Excess of von Mangoldt mass on an interval whose length is in a narrow band. -/
@[expose] def Excess (d x y : ℝ) : Prop :=
  128 ≤ y ∧ y ≤ x ∧ 5 * d * x ≤ y ∧ y ≤ 6 * d * x ∧
    19 / 10 * y ≤ ψ (x + y) - ψ x

private theorem detect_excess {d x y z : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 100)
    (h : Excess d x y) (hl : (x - 1) / (1 + d) ≤ z) (hu : z ≤ x / (1 + d)) :
    x / 2 ≤ z ∧ Anomaly d z := by
  obtain ⟨hy, hyx, hlo, hup, hψ⟩ := h
  have hx : 128 ≤ x := hy.trans hyx
  have hp : 0 < 1 + d := by positivity
  rw [div_le_iff₀ hp] at hl
  rw [le_div_iff₀ hp] at hu
  have hz : x / 2 ≤ z := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hl, hx, mul_le_mul_of_nonneg_left hd' (by linarith : 0 ≤ x)]
  have hz' : z ≤ x := by linarith [mul_nonneg (by linarith : 0 ≤ z) hd.le]
  have hcover : x + y ≤ z * (1 + 8 * d) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hd', hy, hup, mul_le_mul_of_nonneg_right hl
      (by positivity : 0 ≤ 1 + 8 * d), mul_le_mul_of_nonneg_left hd' (by linarith : 0 ≤ y)]
  refine ⟨hz, by linarith, ?_, Or.inl ?_⟩
  · linarith only [hy, hup, mul_le_mul_of_nonneg_left hz hd.le]
  · refine le_trans ?_ (hψ.trans (sub_le_sub (Chebyshev.psi_mono hcover) (Chebyshev.psi_mono hu)))
    linarith only [hlo, mul_le_mul_of_nonneg_left hz' hd.le]

private theorem segment_integral {F : ℝ → ℝ} {X d x : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1 / 100) (hx : x ≤ X)
    (hi : IntervalIntegrable F volume ((x - 1) / (1 + d)) (x / (1 + d)))
    (ha : ∀ z ≤ X, Anomaly d z → z ≤ F z) {y : ℝ} (h : Excess d x y) :
    x / 4 ≤ ∫ z in (x - 1) / (1 + d)..x / (1 + d), F z := by
  have hx₀ : 0 ≤ x := by linarith [h.1, h.2.1]
  have hp : 0 < 1 + d := by positivity
  have hu := div_le_self hx₀ (show 1 ≤ 1 + d by linarith)
  have hab := div_le_div_of_nonneg_right (show x - 1 ≤ x by linarith) hp.le
  refine le_trans ?_ (intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := x / 2)) hi ?_)
  · rw [intervalIntegral.integral_const, smul_eq_mul, ← sub_div, sub_sub_cancel]
    have ht : 1 / 2 ≤ 1 / (1 + d) := by gcongr; linarith
    linarith only [mul_le_mul_of_nonneg_right ht hx₀]
  · intro z hz
    obtain ⟨he, hA⟩ := detect_excess hd hd' h hz.1 hz.2
    exact he.trans (ha z (hz.2.trans (hu.trans hx)) hA)

private theorem fiber_card {V : Finset (ℕ × ℕ)} {x : ℕ} {d : ℝ} (hd : 0 < d)
    (h : ∀ p ∈ V, p.1 = x ∧ Excess d x p.2) :
    (#V : ℝ) ≤ 6 * d * x := by
  have he : #V ≤ #(Icc 1 ⌊6 * d * x⌋₊) := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      have hy := (h p hp).2
      have hl : (1 : ℝ) ≤ p.2 := by linarith [hy.1]
      exact mem_Icc.mpr ⟨by exact_mod_cast hl, Nat.le_floor hy.2.2.2.1⟩
    · intro p hp q hq heq
      exact Prod.ext ((h p hp).1.trans (h q hq).1.symm) heq
  rw [Nat.card_Icc, Nat.add_sub_cancel] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))

private theorem fiber_integral {V : Finset (ℕ × ℕ)} {x : ℕ} {F : ℝ → ℝ} {X d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 100) (hx : (x : ℝ) ≤ X)
    (hi : IntervalIntegrable F volume ((x - 1) / (1 + d)) (x / (1 + d)))
    (hn : ∀ z ≤ X, 0 ≤ F z) (ha : ∀ z ≤ X, Anomaly d z → z ≤ F z)
    (h : ∀ p ∈ V, p.1 = x ∧ Excess d x p.2) :
    (#V : ℝ) ≤ 24 * d * ∫ z in (x - 1) / (1 + d)..x / (1 + d), F z := by
  rcases V.eq_empty_or_nonempty with hV | ⟨p, hp⟩
  · rw [hV, card_empty, Nat.cast_zero]
    have hu := div_le_self (Nat.cast_nonneg x : 0 ≤ (x : ℝ)) (show 1 ≤ 1 + d by linarith)
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by gcongr; linarith) fun z hz ↦
      hn z (hz.2.trans (hu.trans hx))
  · have he := segment_integral hd hd' hx hi ha (h p hp).2
    linarith only [fiber_card hd h, mul_le_mul_of_nonneg_left he hd.le]

private theorem integrated_count {S : Finset (ℕ × ℕ)} {X : ℕ} {d : ℝ} {F : ℝ → ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 100) (hi : IntervalIntegrable F volume 0 X)
    (hn : ∀ z ≤ (X : ℝ), 0 ≤ F z) (ha : ∀ z ≤ (X : ℝ), Anomaly d z → z ≤ F z)
    (hS : ∀ p ∈ S, p.1 ≤ X ∧ Excess d p.1 p.2) :
    (#S : ℝ) ≤ 24 * d * ∫ z in (0 : ℝ)..X, F z := by
  let f (p : ℕ × ℕ) := p.1 - 1
  have h₁ (p : ℕ × ℕ) (hp : p ∈ S) : 0 < p.1 := by
    have h := (hS p hp).2
    exact Nat.cast_pos.mp (show (0 : ℝ) < p.1 by linarith [h.1, h.2.1])
  have hf : (S : Set (ℕ × ℕ)).MapsTo f (range X) := by
    intro p hp
    have := (hS p hp).1
    have := h₁ p hp
    exact mem_range.mpr (by unfold f; omega)
  let a (k : ℕ) := (k : ℝ) / (1 + d)
  have h₀ : a 0 = 0 := by simp [a]
  have hX (k : ℕ) (hk : k ≤ X) : a k ∈ Set.Icc (0 : ℝ) X :=
    ⟨by unfold a; positivity, (div_le_self (Nat.cast_nonneg _) (by linarith : 1 ≤ 1 + d)).trans
      (Nat.cast_le.mpr hk)⟩
  have hint (k : ℕ) (hk : k < X) : IntervalIntegrable F volume (a k) (a (k + 1)) := by
    refine hi.mono_set ?_
    rw [Set.uIcc_of_le (Nat.cast_nonneg _)]
    exact Set.uIcc_subset_Icc (hX k hk.le) (hX _ hk)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [h₀] at hsum
  have hmono := intervalIntegral.integral_mono_interval le_rfl (hX X le_rfl).1
    (hX X le_rfl).2 (f := F) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hn z hz.2) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum.le.trans hmono) (by positivity))
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum, Finset.mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have he : a k = ((↑(k + 1) : ℝ) - 1) / (1 + d) := by simp [a]
  rw [he]
  have hInt := hint k (mem_range.mp hk)
  rw [he] at hInt
  refine fiber_integral hd hd' (Nat.cast_le.mpr (mem_range.mp hk)) hInt hn ha ?_
  intro p hp
  obtain ⟨hp, hfk⟩ := mem_filter.mp hp
  have hx : p.1 = k + 1 := by unfold f at hfk; have := h₁ p hp; omega
  exact ⟨hx, hx ▸ (hS p hp).2⟩

/-- The number of excess intervals at a fixed relative scale is
`O(X (1 + log X)²)`, independently of the scale. -/
theorem exists_excess_card_le (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ {X : ℕ} {d : ℝ}, 1 ≤ X → 0 < d → d ≤ 1 / 100 →
      ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, p.1 ≤ X ∧ Excess d p.1 p.2) →
        (#S : ℝ) ≤ C * X * (1 + log X) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := exists_anomaly_majorant h
  refine ⟨24 * C, by positivity, fun {X d} hX hd hd' S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with hs | ⟨p, hp⟩
  · rw [hs, card_empty, Nat.cast_zero]; positivity
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  obtain ⟨hxX, hy, -, -, hy', -⟩ := hS p hp
  have hT : 1 / (8 * d) ≤ X := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hy, hy', mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxX : (p.1 : ℝ) ≤ X)
      hd.le, mul_nonneg hd.le (Nat.cast_nonneg X : (0 : ℝ) ≤ X)]
  have hl := log_le_log (by positivity) hT
  have h₀ := log_nonneg (show 1 ≤ 1 / (8 * d) by rw [le_div_iff₀ (by positivity)]; linarith)
  obtain ⟨F, hi, hn, ha, hu⟩ := hc (zero_lt_one.trans_le hx) hd (by linarith)
  refine (integrated_count hd hd' hi hn ha hS).trans ?_
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 24 * d)).trans ?_
  rw [← mul_assoc, show 24 * d * (C * (X / d)) = 24 * C * (X : ℝ) by field_simp]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)

end TauCeti
