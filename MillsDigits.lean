/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Mills
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Primality

/-!
# Computing the least Mills constant by rational bounds

Checking that each integer is the first prime after the preceding cube has two parts.
Lucas certificates prove primality. For every skipped integer a failure of Fermat's
congruence witnesses compositeness. Integer powers then bound the real constant.
The candidates can be compared with OEIS A051254. No table is taken as an axiom.
-/

public section

namespace Mills

open Mathlib.Tactic.Primality

private theorem fermat_two {p : ℕ} (hp : p.Prime) (h : 2 < p) : powMod 2 p p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [powMod_def, ← ZMod.val_natCast, Nat.cast_pow, ZMod.pow_card, ZMod.val_natCast,
    Nat.mod_eq_of_lt h]

private theorem after_cube_eq (a p : ℕ) (ha : 2 < a ^ 3) (h : a ^ 3 < p) (hp : p.Prime)
    (check : (List.range (p - (a ^ 3 + 1))).all
      (fun i ↦ let q := a ^ 3 + 1 + i; powMod 2 q q != 2) = true) :
    after (a ^ 3) = p := by
  apply (after_le h hp).antisymm
  by_contra! hs
  have hq := lt_after (a ^ 3)
  have he := List.all_eq_true.mp check (after (a ^ 3) - (a ^ 3 + 1))
    (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hq, fermat_two (prime_after _) (ha.trans hq), bne_self_eq_false]
    at he
  contradiction

/-- A decimal certificate requires just two integer comparisons at the appropriate power. -/
private theorem digits_of_term {n q : ℕ} (hq : term 3 n = q) (d m : ℕ)
    (hl : m ^ (3 ^ (n + 1)) ≤ q * (10 ^ d) ^ (3 ^ (n + 1)))
    (hu : (q + 1) * (10 ^ d) ^ (3 ^ (n + 1)) ≤ (m + 1) ^ (3 ^ (n + 1))) :
    ⌊constant 3 * (10 : ℝ) ^ d⌋₊ = m := by
  have hp : 0 < constant 3 := zero_lt_one.trans (one_lt_constant le_rfl)
  have hx := (Nat.floor_eq_iff (by positivity)).mp ((floor_constant le_rfl n).trans hq)
  have hn : 3 ^ (n + 1) ≠ (0 : ℕ) := by positivity
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp
    rw [mul_pow]
    exact le_trans (by exact_mod_cast hl) (mul_le_mul_of_nonneg_right hx.1 (by positivity))
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hn).mp
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hx.2 (by positivity)) (by exact_mod_cast hu)

/-- The greedy sequence starts with 2. -/
theorem term_zero : term 3 0 = 2 := rfl

private theorem term_1 : term 3 1 = 11 := by
  rw [term, term_zero]
  exact after_cube_eq _ _ (by decide) (by decide) (by primality) (by decide +kernel)

private theorem term_2 : term 3 2 = 1361 := by
  rw [term, term_1]
  exact after_cube_eq _ _ (by decide) (by decide) (by primality) (by decide +kernel)

private theorem term_3 : term 3 3 = 2521008887 := by
  rw [term, term_2]
  exact after_cube_eq _ _ (by decide) (by decide) (by primality) (by decide +kernel)

private theorem term_4 : term 3 4 = 16022236204009818131831320183 := by
  rw [term, term_3]
  exact after_cube_eq _ _ (by decide) (by decide) (by primality) (by decide +kernel)

/-- The first 30 digits after the decimal point, with both endpoints checked in integers. -/
theorem first_30_places :
    ⌊constant 3 * (10 : ℝ) ^ 30⌋₊ = 1306377883863080690468614492602 :=
  digits_of_term term_4 _ _ (by decide +kernel) (by decide +kernel)

end Mills
