/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module


public import SquareDensity
import Main

/-!
# Legendre's conjecture outside a polylogarithmic exceptional set

These statements use the community proof of RH. No RH parameter remains.
They allow exceptions, so they do not prove Legendre's conjecture for every n.
-/

public section

namespace PrimeSquares

open Finset Real Filter Asymptotics
open scoped Topology

/-- Count the first X consecutive-square intervals with no prime inside.
There are at most O(log³ X) of them. -/
theorem legendre_exceptions :
    (fun X : ℕ ↦
      (Finset.card ((Icc 1 X).filter fun n ↦
        ((Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime) = ∅) : ℝ)) =O[atTop]
      fun X : ℕ ↦ log X ^ 3 :=
  empty_log_cube_of_riemannHypothesis riemannHypothesis

/-- The same bound includes intervals with up to n/(128 log n) primes. -/
theorem thin_exceptions :
    (fun X : ℕ ↦ (#(thinIndices X) : ℝ)) =O[atTop] fun X : ℕ ↦ log X ^ 3 :=
  thin_log_cube_of_riemannHypothesis riemannHypothesis

/-- The exceptional count grows more slowly than any positive power of X. -/
theorem thin_subpolynomial {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ ↦ (#(thinIndices X) : ℝ) / X ^ ε) atTop (𝓝 0) :=
  thin_div_pow_of_riemannHypothesis riemannHypothesis hε

/-- The proportion of intervals with no prime inside tends to zero. -/
theorem legendre_density :
    Tendsto (fun X : ℕ ↦ (#(emptyIndices X) : ℝ) / X) atTop (𝓝 0) := by
  have ht := thin_subpolynomial (ε := 1) zero_lt_one
  simp only [Real.rpow_one] at ht
  refine squeeze_zero (fun _ ↦ by positivity) (fun X ↦ ?_) ht
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (empty_subset_thin X)))
    (Nat.cast_nonneg _)

end PrimeSquares
