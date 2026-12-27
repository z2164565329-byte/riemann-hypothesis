/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import PrimeWindow
import Cramer
import Main
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Many primes with any prescribed decimal prefix

Given the first `d` decimal digits, set aside `d + 2 * k` more digits.
The whole short interval after the left endpoint of this block fits inside it
when `19 * (d + k) ≤ 2 * 10 ^ k`. We count distinct primes using the quotient
by the place value of the block as the exact prefix test.
-/

public section

open Finset Real

namespace TauCeti

private theorem log_ten_le_nineteen_eighths : log 10 ≤ 19 / 8 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, Nat.cast_ofNat]
  linarith [log_two_lt_d9]

private theorem prefix_bounds {d k n : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ d + k)
    (h₀ : 10 ^ (d - 1) ≤ n) (h₁ : n < 10 ^ d) :
    let x : ℝ := n * 10 ^ (d + 2 * k)
    65536 ≤ x ∧ 3 * 10 ^ (d - 1 + k) ≤ √x ∧ √x ≤ 10 ^ (d + k) ∧
      x < (10 : ℝ) ^ (2 * (d + k)) := by
  intro x
  have hlo : (10 : ℝ) ^ (d - 1 + (d + 2 * k)) ≤ x := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₀) (by positivity)
  have hhi : x < (10 : ℝ) ^ (2 * (d + k)) := by
    rw [show 2 * (d + k) = d + (d + 2 * k) by omega, pow_add]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h₁) (by positivity)
  refine ⟨?_, le_sqrt_of_sq_le ?_, sqrt_le_iff.mpr ⟨by positivity, ?_⟩, hhi⟩
  · refine le_trans ?_ hlo
    exact le_trans (by norm_num : (65536 : ℝ) ≤ 10 ^ 5)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · refine le_trans ?_ hlo
    rw [mul_pow, ← pow_mul, show d - 1 + (d + 2 * k) = (d - 1 + k) * 2 + 1 by omega,
      pow_succ (10 : ℝ), mul_comm (3 ^ 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  · rw [← pow_mul, mul_comm (d + k)]
    exact hhi.le

private theorem prefix_log_bound {d k : ℕ} {x : ℝ} (hx : 0 < x)
    (hhi : x < (10 : ℝ) ^ (2 * (d + k))) (hk : 19 * (d + k) ≤ 2 * 10 ^ k) :
    log x ≤ 10 ^ k / 2 := by
  apply le_trans (log_le_log hx hhi.le)
  rw [log_pow]
  refine (mul_le_mul_of_nonneg_left log_ten_le_nineteen_eighths (Nat.cast_nonneg _)).trans ?_
  push_cast
  have h : 19 * ((d : ℝ) + k) ≤ 2 * 10 ^ k := by exact_mod_cast hk
  linarith

private theorem count_prefix_le {n b N : ℕ} {x y : ℝ} (hx : x = (n : ℝ) * b)
    (hy : y < x + b) (hN : (n + 1) * b ≤ N) :
    #((Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) ≤
      #((range N).filter fun p ↦ p.Prime ∧ p / b = n) := by
  refine card_le_card fun p hp ↦ ?_
  obtain ⟨hp, hprime⟩ := mem_filter.mp hp
  obtain ⟨hpl, hpu⟩ := mem_Ioc.mp hp
  have hlow : n * b ≤ p := by
    rw [hx, ← Nat.cast_mul, Nat.floor_natCast] at hpl
    exact hpl.le
  have hup : p < (n + 1) * b := by
    have hy₀ : 0 ≤ y := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hpu
      omega
    have hu := ((Nat.le_floor_iff hy₀).mp hpu).trans_lt hy
    rw [hx, ← add_one_mul] at hu
    exact_mod_cast hu
  exact mem_filter.mpr ⟨mem_range.mpr (hup.trans_le hN), hprime, Nat.div_eq_of_lt_le hlow hup⟩

/-- Prescribe any nonzero leading block of `d` decimal digits. Appending
`d + 2*k` digits gives more than `6 * 10^(d-1)` distinct primes, whenever
`d+k ≥ 3` and `19*(d+k) ≤ 2*10^k`. -/
theorem prime_prefix_of_riemannHypothesis (h : RiemannHypothesis)
    {d k n : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ d + k) (hk : 19 * (d + k) ≤ 2 * 10 ^ k)
    (h₀ : 10 ^ (d - 1) ≤ n) (h₁ : n < 10 ^ d) :
    6 * 10 ^ (d - 1) < #((range (10 ^ (2 * (d + k)))).filter fun p ↦
      p.Prime ∧ p / 10 ^ (d + 2 * k) = n) := by
  let x : ℝ := n * 10 ^ (d + 2 * k)
  obtain ⟨hx, hs, hu, hhi⟩ := prefix_bounds hd hm h₀ h₁
  have hx₀ : 0 < x := by unfold x; linarith only [hx]
  have hl := prefix_log_bound hx₀ hhi hk
  have hl₀ : 0 < log x := log_pos (by unfold x; linarith only [hx])
  have hlo : 6 * (10 : ℝ) ^ (d - 1) ≤ √x / log x := by
    rw [le_div_iff₀ hl₀]
    calc
      _ ≤ 6 * 10 ^ (d - 1) * (10 ^ k / 2) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 3 * 10 ^ (d - 1 + k) := by rw [pow_add]; ring
      _ ≤ _ := hs
  have hy : x + √x * log x < x + ((10 ^ (d + 2 * k) : ℕ) : ℝ) := by
    push_cast
    refine add_lt_add_right ((mul_le_mul hu hl hl₀.le (by positivity)).trans_lt ?_) _
    rw [show d + 2 * k = d + k + k by omega, pow_add _ (d + k)]
    linarith [show (0 : ℝ) < 10 ^ (d + k) * 10 ^ k by positivity]
  have hN : (n + 1) * 10 ^ (d + 2 * k) ≤ 10 ^ (2 * (d + k)) := by
    rw [show 2 * (d + k) = d + (d + 2 * k) by omega,
      pow_add (10 : ℕ) d (d + 2 * k)]
    exact Nat.mul_le_mul_right _ h₁
  have hc := hlo.trans_lt (sqrt_div_log_lt_primeCounting_sub_of_riemannHypothesis h hx)
  rw [Chebyshev.primeCounting_sub_eq_card_filter_Ioc
    (le_add_of_nonneg_right (by positivity))] at hc
  exact lt_of_lt_of_le (by exact_mod_cast hc)
    (count_prefix_le (by unfold x; push_cast; rfl) hy hN)

/-- A block of `10^s` prescribed decimal digits, with only `2s+2` digits of
overhead beyond doubling the length. -/
theorem prime_prefix_pow_ten_of_riemannHypothesis (h : RiemannHypothesis)
    (s : ℕ) (hs : 2 ≤ s) {n : ℕ}
    (h₀ : 10 ^ (10 ^ s - 1) ≤ n) (h₁ : n < 10 ^ (10 ^ s)) :
    6 * 10 ^ (10 ^ s - 1) < #((range (10 ^ (2 * (10 ^ s + (s + 1))))).filter fun p ↦
      p.Prime ∧ p / 10 ^ (10 ^ s + 2 * (s + 1)) = n) := by
  have he : 19 * (s + 1) ≤ 10 ^ s := by
    clear h₀ h₁ n
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ i _ ih =>
      rw [pow_succ]
      omega
  apply prime_prefix_of_riemannHypothesis h (by omega : 1 ≤ 10 ^ s)
    (by omega : 3 ≤ 10 ^ s + (s + 1)) _ h₀ h₁
  rw [pow_succ]
  omega

end TauCeti

/-- Prescribe the leading decimal digits of every prime counted here. -/
theorem primePrefix {d k n : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ d + k)
    (hk : 19 * (d + k) ≤ 2 * 10 ^ k) (h₀ : 10 ^ (d - 1) ≤ n) (h₁ : n < 10 ^ d) :
    6 * 10 ^ (d - 1) < #((range (10 ^ (2 * (d + k)))).filter fun p ↦
      p.Prime ∧ p / 10 ^ (d + 2 * k) = n) :=
  TauCeti.prime_prefix_of_riemannHypothesis riemannHypothesis hd hm hk h₀ h₁

/-- If the length is `10^s` with `s ≥ 2`, appending `10^s + 2*(s+1)` digits works. -/
theorem primePrefixPowTen (s : ℕ) (hs : 2 ≤ s) {n : ℕ}
    (h₀ : 10 ^ (10 ^ s - 1) ≤ n) (h₁ : n < 10 ^ (10 ^ s)) :
    6 * 10 ^ (10 ^ s - 1) < #((range (10 ^ (2 * (10 ^ s + (s + 1))))).filter fun p ↦
      p.Prime ∧ p / 10 ^ (10 ^ s + 2 * (s + 1)) = n) :=
  TauCeti.prime_prefix_pow_ten_of_riemannHypothesis riemannHypothesis s hs h₀ h₁

/-- Given any 100-digit positive integer, more than `6 * 10^99` distinct
206-digit primes start with those exact 100 digits. -/
theorem primePrefix100 {n : ℕ} (h₀ : 10 ^ 99 ≤ n) (h₁ : n < 10 ^ 100) :
    6 * 10 ^ 99 < #((range (10 ^ 206)).filter fun p ↦
      p.Prime ∧ p / 10 ^ 106 = n) :=
  primePrefixPowTen 2 le_rfl h₀ h₁
