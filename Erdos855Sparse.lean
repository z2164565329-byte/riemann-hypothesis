/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import SparsePairs
public import Erdos855
import Main

/-!
# A nearly linear exceptional set for the second Hardy–Littlewood conjecture

The count includes ties in the first theorem and only genuine violations
in the second. We apply the community theorem `riemannHypothesis` to the
conditional estimates in `SparsePairs`. The constants are not effective here.
-/

public section

namespace Erdos855

open Filter Asymptotics Finset
open scoped Nat.Prime

/-- Even counting equal prime counts, there are at most `O(X log³ X)`
pairs with `2 ≤ y ≤ x ≤ X` and `π(x) + π(y) ≤ π(x+y)`. -/
theorem near_linear_including_ties :
    (fun X : ℕ ↦ ((weakPairs X).card : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) * Real.log X ^ 3 :=
  weakPairs_log_cube_of_riemannHypothesis riemannHypothesis

/-- The same bound for the possible counterexamples, with the counting
convention of Chahal, Elma, Fellini, Vatwani and Vo, Corollary 1.5. -/
theorem near_linear_exceptions :
    (fun X : ℕ ↦ ((exceptions X).card : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) * Real.log X ^ 3 :=
  exceptions_log_cube_of_riemannHypothesis riemannHypothesis

/-- Explicit statement with no auxiliary definitions. -/
theorem near_linear_statement :
    (fun X : ℕ ↦
      (Finset.card (((Icc 2 X) ×ˢ (Icc 2 X)).filter
        (fun p ↦ p.2 ≤ p.1 ∧ π p.1 + π p.2 ≤ π (p.1 + p.2))) : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) * Real.log X ^ 3 :=
  near_linear_including_ties

end Erdos855
