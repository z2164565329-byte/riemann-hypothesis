/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime

/-!
# Short prime intervals up to 65536

A chain of 90 primes covers every real starting point, with upper bound
`t + (5/2) t^(3/5)`. Both the fifth-power comparisons and primality are
verified by Lean, so no prime-gap table enters the larger theorem.
-/

open Real

namespace PrimePowers

private def Cover (a b : ℕ) : Prop :=
  ∀ x : ℝ, a ≤ x → x < b → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 5 / 2 * x ^ (3 / 5 : ℝ)

private theorem Cover.join {a b c : ℕ} (hab : Cover a b) (hbc : Cover b c) : Cover a c := by
  intro x hax hxc
  rcases lt_or_ge x (b : ℝ) with h | h
  · exact hab x hax h
  · exact hbc x h hxc

private theorem step (a p : ℕ) (h : 32 * (p - a) ^ 5 ≤ 3125 * a ^ 3) (hp : p.Prime) :
    Cover a p := by
  intro x hax hxp
  refine ⟨p, hp, hxp, ?_⟩
  have hx : 0 ≤ x := (Nat.cast_nonneg _).trans hax
  have hap : a ≤ p := Nat.cast_le (α := ℝ) |>.mp (hax.trans hxp.le)
  have ht : 32 * ((p - a : ℕ) : ℝ) ^ 5 ≤ 3125 * (a : ℝ) ^ 3 := by exact_mod_cast h
  rw [Nat.cast_sub hap] at ht
  have hw : (p : ℝ) - a ≤ 5 / 2 * x ^ (3 / 5 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (sub_nonneg.mpr (hax.trans hxp.le)) (by positivity)
      (by decide : 5 ≠ 0)).mp
    rw [mul_pow, ← rpow_mul_natCast hx, show (3 / 5 : ℝ) * (5 : ℕ) = (3 : ℕ) by norm_num,
      rpow_natCast]
    have hax' : (a : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
    linarith only [ht, hax']
  linarith

private theorem cover1 : Cover 1 151 := by
  refine (step 1 3 (by decide) (by norm_num)).join ?_
  refine (step 3 7 (by decide) (by norm_num)).join ?_
  refine (step 7 13 (by decide) (by norm_num)).join ?_
  refine (step 13 23 (by decide) (by norm_num)).join ?_
  refine (step 23 37 (by decide) (by norm_num)).join ?_
  refine (step 37 53 (by decide) (by norm_num)).join ?_
  refine (step 53 79 (by decide) (by norm_num)).join ?_
  refine (step 79 113 (by decide) (by norm_num)).join ?_
  exact step 113 151 (by decide) (by norm_num)

private theorem cover151 : Cover 151 929 := by
  refine (step 151 199 (by decide) (by norm_num)).join ?_
  refine (step 199 257 (by decide) (by norm_num)).join ?_
  refine (step 257 317 (by decide) (by norm_num)).join ?_
  refine (step 317 389 (by decide) (by norm_num)).join ?_
  refine (step 389 467 (by decide) (by norm_num)).join ?_
  refine (step 467 563 (by decide) (by norm_num)).join ?_
  refine (step 563 673 (by decide) (by norm_num)).join ?_
  refine (step 673 797 (by decide) (by norm_num)).join ?_
  exact step 797 929 (by decide) (by norm_num)

private theorem cover929 : Cover 929 2767 := by
  refine (step 929 1069 (by decide) (by norm_num)).join ?_
  refine (step 1069 1231 (by decide) (by norm_num)).join ?_
  refine (step 1231 1409 (by decide) (by norm_num)).join ?_
  refine (step 1409 1601 (by decide) (by norm_num)).join ?_
  refine (step 1601 1801 (by decide) (by norm_num)).join ?_
  refine (step 1801 2017 (by decide) (by norm_num)).join ?_
  refine (step 2017 2251 (by decide) (by norm_num)).join ?_
  refine (step 2251 2503 (by decide) (by norm_num)).join ?_
  exact step 2503 2767 (by decide) (by norm_num)

private theorem cover2767 : Cover 2767 5987 := by
  refine (step 2767 3049 (by decide) (by norm_num)).join ?_
  refine (step 3049 3347 (by decide) (by norm_num)).join ?_
  refine (step 3347 3671 (by decide) (by norm_num)).join ?_
  refine (step 3671 4013 (by decide) (by norm_num)).join ?_
  refine (step 4013 4373 (by decide) (by norm_num)).join ?_
  refine (step 4373 4751 (by decide) (by norm_num)).join ?_
  refine (step 4751 5147 (by decide) (by norm_num)).join ?_
  refine (step 5147 5563 (by decide) (by norm_num)).join ?_
  exact step 5563 5987 (by decide) (by norm_num)

private theorem cover5987 : Cover 5987 10837 := by
  refine (step 5987 6427 (by decide) (by norm_num)).join ?_
  refine (step 6427 6907 (by decide) (by norm_num)).join ?_
  refine (step 6907 7393 (by decide) (by norm_num)).join ?_
  refine (step 7393 7907 (by decide) (by norm_num)).join ?_
  refine (step 7907 8447 (by decide) (by norm_num)).join ?_
  refine (step 8447 9013 (by decide) (by norm_num)).join ?_
  refine (step 9013 9601 (by decide) (by norm_num)).join ?_
  refine (step 9601 10211 (by decide) (by norm_num)).join ?_
  exact step 10211 10837 (by decide) (by norm_num)

private theorem cover10837 : Cover 10837 17581 := by
  refine (step 10837 11491 (by decide) (by norm_num)).join ?_
  refine (step 11491 12163 (by decide) (by norm_num)).join ?_
  refine (step 12163 12853 (by decide) (by norm_num)).join ?_
  refine (step 12853 13577 (by decide) (by norm_num)).join ?_
  refine (step 13577 14327 (by decide) (by norm_num)).join ?_
  refine (step 14327 15101 (by decide) (by norm_num)).join ?_
  refine (step 15101 15901 (by decide) (by norm_num)).join ?_
  refine (step 15901 16729 (by decide) (by norm_num)).join ?_
  exact step 16729 17581 (by decide) (by norm_num)

private theorem cover17581 : Cover 17581 26399 := by
  refine (step 17581 18461 (by decide) (by norm_num)).join ?_
  refine (step 18461 19333 (by decide) (by norm_num)).join ?_
  refine (step 19333 20261 (by decide) (by norm_num)).join ?_
  refine (step 20261 21211 (by decide) (by norm_num)).join ?_
  refine (step 21211 22193 (by decide) (by norm_num)).join ?_
  refine (step 22193 23203 (by decide) (by norm_num)).join ?_
  refine (step 23203 24239 (by decide) (by norm_num)).join ?_
  refine (step 24239 25307 (by decide) (by norm_num)).join ?_
  exact step 25307 26399 (by decide) (by norm_num)

private theorem cover26399 : Cover 26399 37493 := by
  refine (step 26399 27509 (by decide) (by norm_num)).join ?_
  refine (step 27509 28661 (by decide) (by norm_num)).join ?_
  refine (step 28661 29837 (by decide) (by norm_num)).join ?_
  refine (step 29837 31039 (by decide) (by norm_num)).join ?_
  refine (step 31039 32261 (by decide) (by norm_num)).join ?_
  refine (step 32261 33529 (by decide) (by norm_num)).join ?_
  refine (step 33529 34819 (by decide) (by norm_num)).join ?_
  refine (step 34819 36137 (by decide) (by norm_num)).join ?_
  exact step 36137 37493 (by decide) (by norm_num)

private theorem cover37493 : Cover 37493 51047 := by
  refine (step 37493 38873 (by decide) (by norm_num)).join ?_
  refine (step 38873 40289 (by decide) (by norm_num)).join ?_
  refine (step 40289 41737 (by decide) (by norm_num)).join ?_
  refine (step 41737 43207 (by decide) (by norm_num)).join ?_
  refine (step 43207 44711 (by decide) (by norm_num)).join ?_
  refine (step 44711 46237 (by decide) (by norm_num)).join ?_
  refine (step 46237 47809 (by decide) (by norm_num)).join ?_
  refine (step 47809 49411 (by decide) (by norm_num)).join ?_
  exact step 49411 51047 (by decide) (by norm_num)

private theorem cover51047 : Cover 51047 67169 := by
  refine (step 51047 52711 (by decide) (by norm_num)).join ?_
  refine (step 52711 54413 (by decide) (by norm_num)).join ?_
  refine (step 54413 56131 (by decide) (by norm_num)).join ?_
  refine (step 56131 57881 (by decide) (by norm_num)).join ?_
  refine (step 57881 59671 (by decide) (by norm_num)).join ?_
  refine (step 59671 61493 (by decide) (by norm_num)).join ?_
  refine (step 61493 63353 (by decide) (by norm_num)).join ?_
  refine (step 63353 65239 (by decide) (by norm_num)).join ?_
  exact step 65239 67169 (by decide) (by norm_num)

/-- A short forward interval with no numerical hypotheses other than the given range. -/
public theorem fiveHalves_small {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 65536) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 5 / 2 * x ^ (3 / 5 : ℝ) := by
  have h : Cover 1 67169 := by
    refine cover1.join ?_
    refine cover151.join ?_
    refine cover929.join ?_
    refine cover2767.join ?_
    refine cover5987.join ?_
    refine cover10837.join ?_
    refine cover17581.join ?_
    refine cover26399.join ?_
    refine cover37493.join ?_
    exact cover51047
  exact h x (by simpa using hx) (by norm_num; linarith)

end PrimePowers
