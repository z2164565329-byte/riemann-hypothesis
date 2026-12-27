/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import ShortMeanSquare

/-!
# Prime counts between consecutive squares

Call a square interval thin if it contains at most `n/(128 log n)` primes.
A thin interval must pay either in the mass of higher prime powers or in
the integrated majorant for low values of the Chebyshev function. We keep
these two contributions separate until both are summed over a dyadic block.
-/

public section

namespace PrimeSquares

open Real Finset MeasureTheory TauCeti
open scoped Chebyshev

/-- Primes strictly between two consecutive squares. -/
@[expose] def betweenSquares (n : ℕ) : Finset ℕ :=
  (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime

/-- The count falls below a fixed proportion of its expected size. -/
@[expose] def Thin (n : ℕ) : Prop :=
  (#(betweenSquares n) : ℝ) ≤ n / (128 * log n)

/-- Contribution of higher powers of primes up to the square of `n`. -/
@[expose] noncomputable def extra (n : ℕ) : ℝ := ψ ((n : ℝ) ^ 2) - θ ((n : ℝ) ^ 2)

theorem extra_mono : Monotone extra := by
  intro a b hab
  unfold extra
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (Ioc_subset_Ioc le_rfl (Nat.floor_mono (by gcongr)))
  · exact fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

private theorem upper_not_prime (n : ℕ) : ¬ Nat.Prime ((n + 1) ^ 2) := by
  intro hp
  rw [sq] at hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_mul_right (n + 1) (n + 1)) with h | h
  · rw [h, one_mul] at hp
    exact Nat.not_prime_one hp
  · have hn : 1 < n + 1 := by nlinarith [hp.two_le]
    nlinarith

private theorem closed_primes (n : ℕ) :
    (Ioc ⌊(n : ℝ) ^ 2⌋₊ ⌊((n : ℝ) + 1) ^ 2⌋₊).filter Nat.Prime = betweenSquares n := by
  rw [← Nat.cast_pow, ← Nat.cast_add_one, ← Nat.cast_pow, Nat.floor_natCast, Nat.floor_natCast]
  ext p
  simp only [betweenSquares, mem_filter, mem_Ioc, mem_Ioo]
  exact ⟨fun ⟨⟨hl, hu⟩, hp⟩ ↦ ⟨⟨hl, hu.lt_of_ne fun he ↦ upper_not_prime n (he ▸ hp)⟩, hp⟩,
    fun ⟨⟨hl, hu⟩, hp⟩ ↦ ⟨⟨hl, hu.le⟩, hp⟩⟩

theorem theta_short_of_thin {n : ℕ} (hn : 2 ≤ n) (ht : Thin n) :
    θ (((n : ℝ) + 1) ^ 2) - θ ((n : ℝ) ^ 2) ≤ (n : ℝ) / 32 := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl := log_pos (show 1 < (n : ℝ) by linarith)
  have he := Chebyshev.theta_sub_theta_le_card_mul_log
    (y := (n : ℝ) ^ 2) (le_refl (((n : ℝ) + 1) ^ 2))
  rw [closed_primes] at he
  have hu : log (((n : ℝ) + 1) ^ 2) ≤ 4 * log n := by
    have h := log_le_log (by positivity) (show (n : ℝ) + 1 ≤ n ^ 2 by nlinarith)
    rw [log_pow, Nat.cast_ofNat] at h ⊢
    linarith
  refine he.trans ((mul_le_mul ht hu (log_nonneg (by nlinarith)) (by positivity)).trans_eq ?_)
  field_simp
  ring

private theorem geometry {N n z : ℝ} (hN : 32 ≤ N) (hn : N ≤ n) (hn' : n ≤ 2 * N)
    (hl : n ^ 2 ≤ z) (hu : z ≤ n ^ 2 + N / 2) :
    let d := 1 / (32 * N)
    12 ≤ z ∧ 1 ≤ d * z ∧ N / 8 ≤ 7 * d * z ∧
      z * (1 + 8 * d) * (1 + d) ≤ (n + 1) ^ 2 := by
  intro d
  have hp : 0 < N := by linarith
  have hz : N ^ 2 ≤ z := by nlinarith
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 / 16 := by unfold d; rw [div_le_iff₀ (by positivity)]; linarith
  have he : d * (32 * N) = 1 := div_mul_cancel₀ _ (by positivity)
  have h₁ : N / 32 ≤ d * z := by
    linarith only [mul_le_mul_of_nonneg_left hz hd.le, congrArg (fun t ↦ t * N) he]
  have h₂ : d * z ≤ n / 14 := by
    have h : z ≤ 32 * N * n / 14 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ n by linarith)]
    linarith only [mul_le_mul_of_nonneg_left h hd.le, congrArg (fun t ↦ t * n) he]
  refine ⟨by nlinarith, by linarith, by linarith, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hd' (show 0 ≤ d * z by linarith)
  linarith only [hu, hn, hN, hh, h₂]

/-- The first half-block after a square lies in the anomalous set
when the full interval has small von Mangoldt mass. -/
theorem anomaly_of_small_mass {N n z : ℝ} (hN : 32 ≤ N) (hn : N ≤ n) (hn' : n ≤ 2 * N)
    (hl : n ^ 2 ≤ z) (hu : z ≤ n ^ 2 + N / 2)
    (h : ψ ((n + 1) ^ 2) - ψ (n ^ 2) ≤ N / 8) :
    Anomaly (1 / (32 * N)) z := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := geometry hN hn hn' hl hu
  exact ⟨h₁, h₂, Or.inr ((sub_le_sub (Chebyshev.psi_mono h₄) (Chebyshev.psi_mono hl)).trans
    (h.trans h₃))⟩

end PrimeSquares
