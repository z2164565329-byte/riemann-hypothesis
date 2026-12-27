/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Log

/-!
# A local bound for prime powers

On a narrow interval `(R², S²]`, split the usual error allowance `θ(S)`.
Primes up to `T` can contribute higher powers. A larger prime can contribute
only its square, hence its base must be in `(R,S]`. No prime base contributes
twice when `S² ≤ 2R²` and the left endpoint is excluded.
-/

public section

namespace Chebyshev

open Finset Real
open scoped Chebyshev

/-- Write `ψ` and `θ` over a common finite set of primes. -/
private theorem common_sum {t y : ℝ} (h : t ≤ y) :
    ψ t = ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p.log ⌊t⌋₊ : ℝ) * log p ∧
    θ t = ∑ p ∈ Nat.primesLE ⌊y⌋₊, if p ≤ ⌊t⌋₊ then log p else 0 := by
  constructor
  · rw [psi_eq_psi_coe_floor, psi_eq_sum_mul_log_prime]
    refine sum_subset (Nat.primesLE_mono (Nat.floor_mono h)) fun p hp hn ↦ ?_
    have hlt : ⌊t⌋₊ < p := lt_of_not_ge fun h' ↦
      hn (Nat.mem_primesLE.mpr ⟨h', Nat.prime_of_mem_primesLE hp⟩)
    simp [Nat.log_eq_zero_iff.mpr (Or.inl hlt)]
  · rw [theta_eq_sum_primesLE, ← sum_filter]
    congr 1
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    have := Nat.floor_mono h
    grind

private theorem one_step {p : ℕ} (hp : p.Prime) {x y : ℝ} (h : y ≤ 2 * x) (hy : 0 ≤ y) :
    p.log ⌊y⌋₊ ≤ p.log ⌊x⌋₊ + 1 := by
  have hf : ⌊y⌋₊ < 2 * (⌊x⌋₊ + 1) := by
    have h' : (⌊y⌋₊ : ℝ) < 2 * (⌊x⌋₊ + 1) := by
      linarith [Nat.floor_le hy, Nat.lt_floor_add_one x]
    exact_mod_cast h'
  refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega) (hf.trans_le ?_))
  rw [pow_succ, mul_comm 2]
  exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self hp.one_lt _) hp.two_le

/-- Above `T` only squares can contribute, and they require a base greater than `R`. -/
private theorem local_log {p : ℕ} (hp : p.Prime) (R S T : ℝ)
    (hr : 1 ≤ R) (hrs : R ≤ S) (hs : S ^ 2 ≤ 2 * R ^ 2) (ht : S ^ 2 ≤ T ^ 3)
    (ht₀ : 0 ≤ T) :
    p.log ⌊S ^ 2⌋₊ - p.log ⌊R ^ 2⌋₊ ≤
      (if ⌊R ^ 2⌋₊ < p then 1 else 0) +
      (if p ≤ ⌊T⌋₊ then 1 else 0) + (if ⌊R⌋₊ < p ∧ p ≤ ⌊S⌋₊ then 1 else 0) := by
  have h := one_step hp hs (sq_nonneg S)
  by_cases hpT : p ≤ ⌊T⌋₊
  · simp only [hpT, ↓reduceIte]
    omega
  have h₃ : p.log ⌊S ^ 2⌋₊ < 3 := by
    apply Nat.log_lt_of_lt_pow' (by decide)
    by_contra! he
    have hpt := lt_of_not_ge ((Nat.le_floor_iff' hp.ne_zero).not.mp hpT)
    have hb : (p : ℝ) ^ 3 ≤ S ^ 2 := (by exact_mod_cast he : (p : ℝ) ^ 3 ≤ ⌊S ^ 2⌋₊).trans
      (Nat.floor_le (sq_nonneg _))
    exact (pow_lt_pow_left₀ hpt ht₀ (by decide : 3 ≠ 0)).not_ge
      (hb.trans ht)
  rcases le_or_gt p ⌊R⌋₊ with hpR | hpR
  · have hl : 2 ≤ p.log ⌊R ^ 2⌋₊ := by
      apply Nat.le_log_of_pow_le hp.one_lt
      apply Nat.le_floor
      rw [Nat.cast_pow]
      have := (Nat.le_floor_iff' hp.ne_zero).mp hpR
      gcongr
    omega
  rcases le_or_gt p ⌊S⌋₊ with hpS | hpS
  · rw [ite_eq_left (show ⌊R⌋₊ < p ∧ p ≤ ⌊S⌋₊ from ⟨hpR, hpS⟩)]
    omega
  have h₂ : p.log ⌊S ^ 2⌋₊ < 2 := by
    apply Nat.log_lt_of_lt_pow' (by decide)
    rw [Nat.floor_lt (sq_nonneg S), Nat.cast_pow]
    exact pow_lt_pow_left₀ ((Nat.floor_lt (by linarith)).mp hpS) (by linarith) (by decide)
  by_cases hpx : p ≤ ⌊R ^ 2⌋₊
  · have := Nat.log_pos hp.one_lt hpx
    omega
  rw [ite_eq_left (lt_of_not_ge hpx)]
  omega

private theorem indicator_diff {p : ℕ} {u v : ℝ} (huv : u ≤ v) :
    (if p ≤ ⌊v⌋₊ then log p else 0) - (if p ≤ ⌊u⌋₊ then log p else 0) =
    if ⌊u⌋₊ < p ∧ p ≤ ⌊v⌋₊ then log p else 0 := by
  have := Nat.floor_mono huv
  split_ifs <;> first | omega | ring

private theorem indicator_mul (P : Prop) [Decidable P] (a : ℝ) :
    ((if P then 1 else 0 : ℕ) : ℝ) * a = if P then a else 0 := by
  split <;> simp

/-- Count only bases in `(R,S]` for the squares and only bases through `T`
for higher powers. -/
theorem psi_sub_psi_le_theta_sub_theta_add_local
    {R S T : ℝ} (hr : 1 ≤ R) (hrs : R ≤ S) (hs : S ^ 2 ≤ 2 * R ^ 2)
    (ht : S ^ 2 ≤ T ^ 3) (ht₀ : 0 ≤ T) (ht' : T ≤ S ^ 2) :
    ψ (S ^ 2) - ψ (R ^ 2) ≤ θ (S ^ 2) - θ (R ^ 2) + θ T + (θ S - θ R) := by
  have hrs' : R ^ 2 ≤ S ^ 2 := by gcongr
  have hs' : S ≤ S ^ 2 := by nlinarith [hr.trans hrs]
  obtain ⟨h₁, h₂⟩ := common_sum (le_refl (S ^ 2))
  obtain ⟨h₃, h₄⟩ := common_sum hrs'
  rw [h₁, h₃, h₂, h₄, (common_sum ht').2, (common_sum hs').2, (common_sum (hrs.trans hs')).2]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hpy, hp'⟩ := Nat.mem_primesLE.mp hp
  have hlog : 0 ≤ log p := log_nonneg (by exact_mod_cast hp'.one_le)
  rw [← sub_mul, ← Nat.cast_sub (Nat.log_mono_right (Nat.floor_mono hrs')),
    indicator_diff hrs', indicator_diff hrs]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (local_log hp' R S T hr hrs hs ht ht₀)) hlog).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul,
    indicator_mul, indicator_mul, indicator_mul]
  simp only [and_iff_left hpy]

end Chebyshev
