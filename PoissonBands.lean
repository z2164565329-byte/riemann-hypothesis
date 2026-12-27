/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import MellinKernel
public import Cramer
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# Mass in unit bands and a pair sum

For an arbitrary finite set, a logarithmic bound for multiplicity in
each unit band implies a uniform estimate for the Cauchy-weighted sum
of the damped multiplicities about any real ordinate.
-/

public section

namespace MellinMoment

open Finset Real

private theorem band_pair {ι : Type*} {S : Finset ι} {γ w : ι → ℝ} {D : ℝ}
    (hb : ∀ (v : ℝ) (V : Finset ι), V ⊆ S → (∀ i ∈ V, |γ i - v| ≤ 1) →
      ∑ i ∈ V, w i ≤ D) (t : ℝ) (k : ℕ) :
    ∑ i ∈ S with ⌊|γ i - t|⌋₊ = k, w i ≤ 2 * D := by
  let V := S.filter fun i ↦ ⌊|γ i - t|⌋₊ = k
  have hk {i : ι} (hi : i ∈ V) : k ≤ |γ i - t| ∧ |γ i - t| < (k : ℝ) + 1 := by
    rw [← (mem_filter.mp hi).2]
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hs : V ⊆ S := filter_subset _ _
  classical
  rw [← sum_filter_add_sum_filter_not V (fun i ↦ t ≤ γ i) w, two_mul]
  apply add_le_add
  · apply hb (t + k) _ (Subset.trans (filter_subset _ _) hs)
    intro i hi
    obtain ⟨hm, hp⟩ := mem_filter.mp hi
    have he := hk hm
    rw [abs_of_nonneg (sub_nonneg.mpr hp)] at he
    rw [abs_le]
    constructor <;> linarith
  · apply hb (t - k) _ (Subset.trans (filter_subset _ _) hs)
    intro i hi
    obtain ⟨hm, hp⟩ := mem_filter.mp hi
    have he := hk hm
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hp))] at he
    rw [abs_le]
    constructor <;> linarith

private theorem cauchy_sum (n : ℕ) :
    ∑ j ∈ range n, 1 / (1 + (j : ℝ) ^ 2) ≤ 4 := by
  let f (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  calc
    _ ≤ ∑ j ∈ range n, 4 * (f j - f (j + 1)) := by
      refine sum_le_sum fun j _ ↦ ?_
      simp only [f, Nat.cast_add, Nat.cast_one]
      field_simp
      nlinarith [sq_nonneg ((j : ℝ) - 1)]
    _ = 4 * (f 0 - f n) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 4 := by
      have h : 0 ≤ f n := by unfold f; positivity
      have h₀ : f 0 = 1 := by simp [f]
      linarith

/-- A uniform bound for the mass in a unit band implies one for the
Cauchy kernel centered at any height. No bound for the support is needed. -/
theorem sum_cauchy_le {ι : Type*} {S : Finset ι} {γ w : ι → ℝ} {D : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hD : 0 ≤ D)
    (hb : ∀ (v : ℝ) (V : Finset ι), V ⊆ S → (∀ i ∈ V, |γ i - v| ≤ 1) →
      ∑ i ∈ V, w i ≤ D) (t : ℝ) :
    ∑ i ∈ S, w i / (1 + (γ i - t) ^ 2) ≤ 8 * D := by
  let k (i : ι) := ⌊|γ i - t|⌋₊
  let n := S.sup k + 1
  have hk : ∀ i ∈ S, k i ∈ range n :=
    fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  calc
    _ ≤ ∑ i ∈ S, w i / (1 + (k i : ℝ) ^ 2) := by
      refine sum_le_sum fun i hi ↦ div_le_div_of_nonneg_left (hw i hi) (by positivity) ?_
      rw [← sq_abs (γ i - t)]
      exact add_le_add_right (pow_le_pow_left₀ (by positivity) (Nat.floor_le (abs_nonneg _)) 2) _
    _ = ∑ j ∈ range n, ∑ i ∈ S with k i = j, w i / (1 + (k i : ℝ) ^ 2) :=
      (sum_fiberwise_of_maps_to hk _).symm
    _ ≤ ∑ j ∈ range n, 2 * D * (1 / (1 + (j : ℝ) ^ 2)) := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [← mul_div_assoc, mul_one]
      refine le_trans ?_ (div_le_div_of_nonneg_right (band_pair hb t j)
        (by positivity : 0 ≤ 1 + (j : ℝ) ^ 2))
      rw [sum_div]
      exact sum_le_sum fun i hi ↦ by rw [(mem_filter.mp hi).2]
    _ ≤ 8 * D := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (cauchy_sum n) (by positivity : 0 ≤ 2 * D)).trans_eq
        (by ring)

private theorem log_decay {T : ℝ} (hT : 2 ≤ T) (v : ℝ) :
    log (|v| + 2) / (T + |v|) ^ 2 ≤ (1 + log T) / T ^ 2 := by
  let u := T + |v|
  have ht : 0 < T := by linarith
  have hu : T ≤ u := le_add_of_nonneg_right (abs_nonneg _)
  have hp := ht.trans_le hu
  have hl := log_nonneg (by linarith : 1 ≤ T)
  have h : log (|v| + 2) ≤ u / T * (1 + log T) := by
    refine (log_le_log (by positivity) (show |v| + 2 ≤ u by unfold u; linarith)).trans ?_
    have hd := log_sub_log_le_sub_div ht hp
    rw [sub_div, div_self ht.ne'] at hd
    nlinarith [one_le_div ht |>.mpr hu]
  calc
    _ ≤ u / T * (1 + log T) / u ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg u)
    _ = (1 + log T) / (T * u) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hu ht.le)

private theorem mass_one_band {S : Finset ℂ} {m w : ℂ → ℝ} {B T : ℝ}
    (hB : 0 ≤ B) (hT : 2 ≤ T) (hm : ∀ z ∈ S, 0 ≤ m z)
    (hw : ∀ z ∈ S, w z ≤ 32 * (m z / (T + |z.im|) ^ 2))
    (hb : ∀ (v : ℝ) (V : Finset ℂ), V ⊆ S → (∀ z ∈ V, |z.im - v| ≤ 1) →
      ∑ z ∈ V, m z ≤ B * log (|v| + 2))
    (v : ℝ) (V : Finset ℂ) (hV : V ⊆ S) (h : ∀ z ∈ V, |z.im - v| ≤ 1) :
    ∑ z ∈ V, w z ≤ 128 * B * ((1 + log T) / T ^ 2) := by
  have ht : 0 < T := by linarith
  calc
    _ ≤ ∑ z ∈ V, 128 * (m z / (T + |v|) ^ 2) := by
      refine sum_le_sum fun z hz ↦ (hw z (hV hz)).trans ?_
      have h₁ : T + |v| ≤ 2 * (T + |z.im|) := by
        have he := abs_sub_abs_le_abs_sub v z.im
        rw [abs_sub_comm v] at he
        linarith [h z hz, abs_nonneg z.im]
      have hd := pow_le_pow_left₀ (by positivity) h₁ 2
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hd (hm z (hV hz))]
    _ ≤ 128 * (B * log (|v| + 2) / (T + |v|) ^ 2) := by
      rw [← mul_sum, ← sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hb v V hV h)
        (by positivity)) (by norm_num)
    _ ≤ _ := by
      rw [mul_div_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_decay hT v) (by positivity)

/-- The correlation sum of the coefficients saves a power of `T` over
the square of their total absolute mass. This estimate is uniform over
all finite subsets of a spectrum with a logarithmic mass bound. -/
theorem pair_sum_le {S : Finset ℂ} {m w : ℂ → ℝ} {B T : ℝ}
    (hB : 0 ≤ B) (hT : 2 ≤ T) (hm : ∀ z ∈ S, 0 ≤ m z)
    (hp : ∀ z ∈ S, 0 ≤ w z) (hw : ∀ z ∈ S, w z ≤ 32 * (m z / (T + |z.im|) ^ 2))
    (hb : ∀ (v : ℝ) (V : Finset ℂ), V ⊆ S → (∀ z ∈ V, |z.im - v| ≤ 1) →
      ∑ z ∈ V, m z ≤ B * log (|v| + 2)) :
    ∑ i ∈ S, w i * ∑ j ∈ S, w j / (1 + (j.im - i.im) ^ 2) ≤
      131072 * B ^ 2 * ((1 + log T) ^ 2 / T ^ 3) := by
  have ht : 0 < T := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ T)
  have hsum : ∑ i ∈ S, w i ≤ 128 * B * ((1 + log T) / T) := by
    have he := TauCeti.sum_div_add_abs_im_sq_le_of_band_le m hT (le_refl 1) hB hm
      (by simpa only [one_mul] using hb)
    rw [one_mul] at he
    refine (sum_le_sum hw).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 32)).trans_eq (by ring)
  let D := 128 * B * ((1 + log T) / T ^ 2)
  have hd : 0 ≤ D := by unfold D; positivity
  have hrow := sum_cauchy_le (γ := Complex.im) hp hd (mass_one_band hB hT hm hw hb)
  calc
    _ ≤ ∑ i ∈ S, w i * (8 * D) :=
      sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hrow i.im) (hp i hi)
    _ ≤ 128 * B * ((1 + log T) / T) * (8 * D) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by unfold D; ring

end MellinMoment
