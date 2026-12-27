/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import RieszSpectrum
public import ShortAnomaly

/-!
# An integrated bound for abnormal short intervals

At a fixed relative scale `d`, the energy majorant is at least `z`
on each abnormal interval starting at `z`. One integrable function works
for all those starting points. The total integral up to `X` is
`O((X/d) (1 + log(1/(8d)))²)`.
-/

public section

namespace TauCeti

open Real LFunctions MellinMoment MeasureTheory
open scoped Chebyshev

/-- A marked excess on the plateau or a deficit on the support. -/
@[expose] def Anomaly (d z : ℝ) : Prop :=
  12 ≤ z ∧ 1 ≤ d * z ∧
    (19 / 2 * d * z ≤ ψ (z * (1 + 8 * d)) - ψ (z * (1 + d)) ∨
      ψ (z * (1 + 8 * d) * (1 + d)) - ψ z ≤ 7 * d * z)

private theorem spike {X d z u : ℝ} (hX : 0 < X) (hd : 0 < d)
    (hz : 1 ≤ z) (hzX : z ≤ X) (hu : d ^ 2 * z / 2 ≤ √z * (u + d ^ 2 / 4)) :
    z ≤ 16 / (X * d ^ 4) * ((2 * X - z) * u ^ 2) := by
  have hp := zero_lt_one.trans_le hz
  have hs := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ z by simpa)
  have hl : d ^ 2 * √z / 4 ≤ u := by
    have ha : d ^ 2 * √z / 2 ≤ u + d ^ 2 / 4 := by
      apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hp)
      refine le_trans (le_of_eq ?_) hu
      linear_combination d ^ 2 / 2 * sq_sqrt hp.le
    linarith only [ha, mul_le_mul_of_nonneg_left hs (sq_nonneg d)]
  have hh := pow_le_pow_left₀ (by positivity) hl 2
  rw [div_pow, mul_pow, sq_sqrt hp.le, ← pow_mul] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul (show X ≤ 2 * X - z by linarith) hh (by positivity) (by linarith))
    (show 0 ≤ 16 / (X * d ^ 4) by positivity))
  norm_num
  field_simp
  exact le_rfl

/-- A global majorant for both tails of the distribution of short-interval
prime-power counts, with the same constant at all relative scales. -/
theorem exists_anomaly_majorant (h : RiemannHypothesis) :
    ∃ C > (0 : ℝ), ∀ {X d : ℝ}, 0 < X → 0 < d → d ≤ 1 / 16 →
      ∃ F : ℝ → ℝ, IntervalIntegrable F volume 0 X ∧
        (∀ z ≤ X, 0 ≤ F z) ∧ (∀ z ≤ X, Anomaly d z → z ≤ F z) ∧
        (∫ z in (0 : ℝ)..X, F z) ≤ C * (X / d) * (1 + log (1 / (8 * d))) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := exists_integral_energy_amplitude_le h
  refine ⟨32768 * C, by positivity, fun {X d} hX hd hd' ↦ ?_⟩
  let T := 1 / (8 * d)
  let r := 1 + d
  let s := 1 + 8 * d
  have hr : 1 ≤ r := by unfold r; linarith
  have hrs : r ≤ s := by unfold r s; linarith
  have hs : s ≤ 2 := by unfold s; linarith
  have hT : 2 ≤ T := by unfold T; rw [le_div_iff₀ (by positivity)]; linarith
  have ht : T * (s - 1) ≤ 1 := by
    unfold T s
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨S, hS, ha⟩ := exists_approximation_mixed h (zero_le_one.trans hr)
    (zero_le_one.trans (hr.trans hrs)) (by positivity : 0 < d ^ 2 / 4)
  have hL : 0 < 2 * X := by positivity
  let c := amplitude r s
  let F := fun z ↦ 16 / (X * d ^ 4) * energy S centered c (2 * X) z
  have hi : IntervalIntegrable F volume 0 (2 * X) :=
    (integrable_energy (fun z hz ↦ centered_re h (hS z hz)) c hL).const_mul _
  have hn (z : ℝ) (hz : z ≤ 2 * X) : 0 ≤ F z :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg _))
  have hx : X ≤ 2 * X := by linarith
  refine ⟨F, hi.mono_set (Set.uIcc_subset_uIcc_left (by
    rw [Set.uIcc_of_le hL.le]; exact ⟨hX.le, hx⟩)), fun z hz ↦ hn z (hz.trans hx), ?_, ?_⟩
  · rintro z hzx ⟨hz, hdz, hz'⟩
    exact spike hX hd (by linarith) hzx ((large_mixed_of_psi hz hd hd' hdz hz').trans
      (ha z (by linarith)))
  refine (intervalIntegral.integral_mono_interval le_rfl hX.le hx
    (f := F) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hn z hz.2) hi).trans ?_
  unfold F
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hc hr hrs hs hL hT ht S hS)
    (by positivity : 0 ≤ 16 / (X * d ^ 4))).trans_eq ?_
  unfold T
  field_simp
  ring

end TauCeti
