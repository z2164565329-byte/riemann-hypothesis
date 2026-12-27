/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import ConsecutivePowers
public import PrimeWindow

/-!
# A prime strictly between each pair of consecutive powers

The input to the interval lemma is discharged by `dudek`, which uses the
community Lean proof of the Riemann hypothesis. Neither the real-power
version nor its specializations take a hypothesis on zeta or on a table of gaps.
-/

public section

namespace PrimePowers

/-- The forward interval used in the proof, valid even for nonintegral points. -/
theorem interval {x : ℝ} (hx : 1 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 3 * x ^ (2 / 3 : ℝ) :=
  TauCeti.exists_prime_le_add_three_mul_rpow_of_dudek dudek hx

/-- Every real exponent at least three works, starting at one. -/
theorem consecutive_real {x k : ℝ} (hx : 1 ≤ x) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ x ^ k < p ∧ (p : ℝ) < (x + 1) ^ k :=
  TauCeti.exists_prime_between_rpow_of_dudek dudek hx hk

/-- The power interval statement at all natural bases and integer exponents at least three. -/
theorem consecutive {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ n ^ k < p ∧ p < (n + 1) ^ k :=
  TauCeti.exists_prime_between_pow_of_dudek dudek hn hk

/-- **There is a prime strictly between every pair of consecutive positive cubes.** -/
theorem between_cubes {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3 :=
  consecutive hn le_rfl

end PrimePowers
