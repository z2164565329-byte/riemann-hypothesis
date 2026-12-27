/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import FiveHalvesSmall
public import RootWindow
public import ConsecutivePowers
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A prime between consecutive powers for every real exponent at least 5/2

Apply the explicit prime window to the square of `R = x^(k/2)`. A tangent
bound for the logarithm gives a step at most `(5/4) R^(1/5)`. Bernoulli's
strict inequality then gives the open right endpoint. This includes all real
starting points and all real exponents at least `5/2`.
-/

public section

namespace PrimePowers

open Real

private theorem log_le_fifth {R : ℝ} (hr : 0 < R) :
    log R - 39 / 20 ≤ 5 / 4 * R ^ (1 / 5 : ℝ) := by
  have h := log_le_sub_one_of_pos (show 0 < R ^ (1 / 5 : ℝ) / 2 ^ 2 by positivity)
  rw [log_div (by positivity) (by positivity), log_rpow hr, log_pow, Nat.cast_ofNat] at h
  linarith only [h, log_two_lt_d9]

/-- For every `R ≥ 1` some prime has its square root in
`(R, R + (5/4) R^(1/5)]`. -/
theorem prime_in_fifth_window {R : ℝ} (hR : 1 ≤ R) :
    ∃ p : ℕ, p.Prime ∧ R ^ 2 < p ∧ (p : ℝ) ≤ (R + 5 / 4 * R ^ (1 / 5 : ℝ)) ^ 2 := by
  have hr := zero_lt_one.trans_le hR
  rcases le_or_gt 256 R with h | h
  · obtain ⟨p, hp, h₁, h₂⟩ := root_window h
    refine ⟨p, hp, h₁, h₂.trans (pow_le_pow_left₀ ?_ (add_le_add_right (log_le_fifth hr) _) 2)⟩
    linarith [log_nonneg hR]
  have hx : R ^ 2 ≤ 65536 := by nlinarith
  obtain ⟨p, hp, h₁, h₂⟩ := fiveHalves_small (one_le_pow₀ hR : 1 ≤ R ^ 2) hx
  have he : (R ^ 2) ^ (3 / 5 : ℝ) = R * R ^ (1 / 5 : ℝ) := by
    rw [← rpow_natCast_mul hr.le, show ((2 : ℕ) : ℝ) * (3 / 5) = 1 + 1 / 5 by norm_num,
      rpow_add hr, rpow_one]
  rw [he] at h₂
  exact ⟨p, hp, h₁, h₂.trans (by nlinarith [sq_nonneg (R ^ (1 / 5 : ℝ))])⟩

private theorem sq_half_power {x : ℝ} (hx : 0 ≤ x) (k : ℝ) :
    (x ^ (k / 2)) ^ 2 = x ^ k := by
  rw [← rpow_mul_natCast hx, show k / 2 * (2 : ℕ) = k by push_cast; ring]

/-- **Primes between consecutive real powers from exponent 5/2 on.**
Both endpoints are strict, the base and exponent may be nonintegral, and
the statement has no hypothesis on the zeros of the zeta function. -/
theorem between_real_powers {x k : ℝ} (hx : 1 ≤ x) (hk : 5 / 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ x ^ k < p ∧ (p : ℝ) < (x + 1) ^ k := by
  have hx₀ := zero_lt_one.trans_le hx
  have hk' : 1 < k / 2 := by linarith
  obtain ⟨p, hp, h₁, h₂⟩ := prime_in_fifth_window (one_le_rpow hx (zero_lt_one.trans hk').le)
  rw [sq_half_power hx₀.le] at h₁
  have hd : 5 / 4 * (x ^ (k / 2)) ^ (1 / 5 : ℝ) ≤ k / 2 * x ^ (k / 2 - 1) := by
    rw [← rpow_mul hx₀.le]
    exact mul_le_mul (by linarith)
      (rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity) (by linarith)
  have h := (add_le_add_right hd (x ^ (k / 2))).trans_lt
    (TauCeti.add_mul_rpow_sub_one_lt_rpow_add_one hx₀ hk')
  refine ⟨p, hp, h₁, h₂.trans_lt ?_⟩
  rw [← sq_half_power (show 0 ≤ x + 1 by positivity) k]
  exact pow_lt_pow_left₀ h (by positivity) (by decide)

/-- In particular every interval between consecutive five-halves powers
of positive integers contains a prime. -/
theorem five_halves {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (5 / 2 : ℝ) < p ∧
      (p : ℝ) < ((n : ℝ) + 1) ^ (5 / 2 : ℝ) :=
  between_real_powers (by exact_mod_cast hn) le_rfl

/-- An equivalent statement in natural numbers only. There is a prime
whose square is strictly between each pair of consecutive fifth powers. -/
theorem prime_square_between_fifths {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 5 < p ^ 2 ∧ p ^ 2 < (n + 1) ^ 5 := by
  obtain ⟨p, hp, h₁, h₂⟩ := five_halves hn
  have hh (x : ℝ) (hx : 0 ≤ x) : (x ^ (5 / 2 : ℝ)) ^ 2 = x ^ 5 := by
    rw [sq_half_power hx, ← rpow_natCast x 5, Nat.cast_ofNat]
  have l := pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0)
  have u := pow_lt_pow_left₀ h₂ (by positivity) (by decide : 2 ≠ 0)
  rw [hh _ (by positivity)] at l u
  exact ⟨p, hp, by exact_mod_cast l, by exact_mod_cast u⟩

end PrimePowers
