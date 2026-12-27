/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Mathlib.NumberTheory.Fermat
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A 206-digit prime beginning with the first 100 significant digits of π

This independent example can be checked with Mathlib alone. Repeated squaring
provides a certificate for primality. Machin's formula and the alternating
arctangent series determine the digits including the leading 3.
-/

public section

namespace PiExample

/-- The proposed decimal prefix, including the units digit. -/
def prefix100 : ℕ :=
  3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067

/-- One example of a 206-digit prime with the specified prefix. -/
def examplePrime : ℕ :=
  31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170670035697571349611984692942979981083346170186829245403164770404131838427971506103965822539250252711913848833

/-- The witness for the power-of-two order certificate. -/
private def witness : ℕ :=
  18324684504445593082773870027975568365494100244430626094775525273471630183585358949522871299474944903839934712617325095833951321484707038510546635531434985304595599762814513009658670689150755877685081496414

/-- Repeated squaring reduced modulo `m` after every step. -/
private noncomputable def squares (m a : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) (a % m) (fun _ r ↦ r ^ 2 % m)

private theorem squares_eq (m a k : ℕ) : squares m a k = a ^ (2 ^ k) % m := by
  induction k with
  | zero => simp [squares]
  | succ k ih =>
    change squares m a k ^ 2 % m = _
    rw [ih, pow_succ (2 : ℕ), pow_mul, ← Nat.pow_mod]

/-- If an odd number has a witness with `a^(2^k) = -1` modulo it,
every prime factor is at least `2^(k+1)+1`. -/
private theorem prime_of_squares {n a k : ℕ} (hn : 1 < n) (ho : ¬2 ∣ n)
    (hs : n < (2 ^ (k + 1)) ^ 2) (hw : squares n a k + 1 = n) : n.Prime := by
  rw [squares_eq] at hw
  have hdiv : n ∣ a ^ (2 ^ k) + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, hw, Nat.mod_self]
  have hp := Nat.minFac_prime hn.ne'
  have hd := Nat.minFac_dvd n
  have h₂ : n.minFac ≠ 2 := fun e ↦ ho (e ▸ hd)
  obtain ⟨b, hb⟩ := Nat.pow_pow_add_primeFactors_one_lt hp h₂ (hd.trans hdiv)
  have hp' : 2 ^ (k + 1) ≤ n.minFac := by
    have hpos : 0 < b := by
      by_contra! h
      rw [show b = 0 by omega, zero_mul, zero_add] at hb
      exact hp.ne_one hb
    rw [hb]
    exact (Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_succ _)
  by_contra h
  exact hs.not_ge ((Nat.pow_le_pow_left hp' 2).trans (Nat.minFac_sq_le_self (by omega) h))

/-- Every modular multiplication in this certificate reduces in the kernel. -/
theorem examplePrime_prime : examplePrime.Prime := by
  exact prime_of_squares (k := 341) (a := witness) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem examplePrime_prefix : examplePrime / 10 ^ 106 = prefix100 := by decide +kernel

theorem examplePrime_length : 10 ^ 205 ≤ examplePrime ∧ examplePrime < 10 ^ 206 := by
  decide +kernel

open Finset Filter Real
open scoped Topology

/-- A rational partial sum for the arctangent of the reciprocal of `q`. -/
private noncomputable def partialArc (q : ℕ) : ℕ → ℚ :=
  Nat.rec (motive := fun _ ↦ ℚ) 0 (fun n s ↦
    s + (-1) ^ n * (((q : ℚ)⁻¹) ^ (2 * n + 1) / (2 * n + 1 : ℕ)))

private theorem partialArc_cast (q n : ℕ) :
    (partialArc q n : ℝ) =
      ∑ i ∈ range n, (-1 : ℝ) ^ i * (((q : ℝ)⁻¹) ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
  induction n with
  | zero => simp [partialArc]
  | succ n ih =>
    change ((partialArc q n + (-1) ^ n * (((q : ℚ)⁻¹) ^ (2 * n + 1) /
      (2 * n + 1 : ℕ)) : ℚ) : ℝ) = _
    rw [sum_range_succ, Rat.cast_add, ih]
    push_cast
    rfl

private theorem arctan_bounds (q : ℕ) (hq : 1 < q) (k : ℕ) :
    (partialArc q (2 * k) : ℝ) ≤ arctan (q : ℝ)⁻¹ ∧
      arctan (q : ℝ)⁻¹ ≤ (partialArc q (2 * k + 1) : ℝ) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  let x := (q : ℝ)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := inv_lt_one_of_one_lt₀ hq'
  let f (i : ℕ) : ℝ := x ^ (2 * i + 1) / (2 * i + 1 : ℕ)
  have hf : Antitone f := by
    intro a b hab
    unfold f
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one hx.le hx'.le (by omega)
    · exact_mod_cast (show 2 * a + 1 ≤ 2 * b + 1 by omega)
  have ht : Tendsto (fun n ↦ ∑ i ∈ range n, (-1 : ℝ) ^ i * f i) atTop (𝓝 (arctan x)) := by
    simpa only [f, mul_div_assoc] using
      (Real.hasSum_arctan (by rw [Real.norm_eq_abs, abs_of_pos hx]; exact hx' : ‖x‖ < 1)).tendsto_sum_nat
  rw [partialArc_cast, partialArc_cast]
  exact ⟨hf.alternating_series_le_tendsto ht k, hf.tendsto_le_alternating_series ht k⟩

/-- Machin's identity with 88 and 28 terms for the two lower bounds.
One more term in each series gives the corresponding upper bounds. -/
theorem pi_prefix : ⌊π * 10 ^ 99⌋₊ = prefix100 := by
  obtain ⟨ha, hb⟩ := arctan_bounds 5 (by decide) 44
  obtain ⟨hc, hd⟩ := arctan_bounds 239 (by decide) 14
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at ha hb hc hd
  have hl : (prefix100 : ℚ) ≤ (16 * partialArc 5 88 - 4 * partialArc 239 29) * 10 ^ 99 := by
    decide +kernel
  have hu : (16 * partialArc 5 89 - 4 * partialArc 239 28) * 10 ^ 99 < (prefix100 : ℚ) + 1 := by
    decide +kernel
  have hl' : (prefix100 : ℝ) ≤
      (16 * (partialArc 5 88 : ℝ) - 4 * (partialArc 239 29 : ℝ)) * 10 ^ 99 := by
    exact_mod_cast hl
  have hu' : (16 * (partialArc 5 89 : ℝ) - 4 * (partialArc 239 28 : ℝ)) * 10 ^ 99 <
      (prefix100 : ℝ) + 1 := by exact_mod_cast hu
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

/-- An explicit 206-digit prime whose leading 100 digits are those of π. -/
theorem pi_prime :
    examplePrime.Prime ∧ 10 ^ 205 ≤ examplePrime ∧ examplePrime < 10 ^ 206 ∧
      examplePrime / 10 ^ 106 = ⌊π * 10 ^ 99⌋₊ :=
  ⟨examplePrime_prime, examplePrime_length.1, examplePrime_length.2,
    examplePrime_prefix.trans pi_prefix.symm⟩

end PiExample
