module

public import NormalizedLastPath
import Mathlib.Tactic.Ring

/-!
# Counting columns without padding them to the largest grid rank

At the j-th diagonal turn the column has length r + (2j + 1)t. Summing these
lengths gives m(n - 1), where n is the final rank. Hence the product of the actual
column counts is strictly smaller than the square root of the uniform count.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Fintype Finset Matrix

variable {P : Parameters} {D : Data P}

/-- Number of columns summed over in the diagonal turn at `(j, j)`. -/
abbrev diagonalColumnCount (j : ℕ) (ϑ : D.MFoldTwist) : ℕ :=
  card (Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing)

/-- The column at step `j` has one entry for each coordinate at `Y^(j+1)_j`. -/
lemma diagonalColumnCount_eq (j : ℕ) (ϑ : D.MFoldTwist) :
    diagonalColumnCount j ϑ =
      card (gridModulus ϑ).ResidueRing ^ (D.r + (2 * j + 1) * D.t) := by
  refine (card_congr Matrix.of.symm).trans ?_
  simp [card_gridIndex]
  congr 1
  ring

/-- The odd numbers from `1` to `2l - 1` sum to `l ^ 2`. -/
lemma sum_diagonal_ranks (D : Data P) (l : ℕ) :
    ∑ j ∈ range l, (D.r + (2 * j + 1) * D.t) = l * (D.r + l * D.t) := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_range_succ, ih]; ring

/-- Across the diagonal, the average column length is one less than the final rank. -/
lemma prod_diagonalColumnCount (ϑ : D.MFoldTwist) :
    ∏ j ∈ range D.m, diagonalColumnCount j ϑ =
      card (gridModulus ϑ).ResidueRing ^ (D.m * (D.n D.m - 1)) := by
  have hn : D.r + D.m * D.t = D.n D.m - 1 := by
    have h := D.r_add_one
    rw [n, mul_add, mul_one]
    omega
  simp only [diagonalColumnCount_eq, prod_pow_eq_pow_sum, sum_diagonal_ranks, hn]

/-- The uniform count equals the square of the actual product times two spare
coordinates per diagonal turn. -/
theorem uniform_eq_square_mul (ϑ : D.MFoldTwist) :
    FirstPath.normalizedBound ϑ =
      (∏ j ∈ range D.m, diagonalColumnCount j ϑ) ^ 2 *
      card (gridModulus ϑ).ResidueRing ^ (2 * D.m) := by
  rw [prod_diagonalColumnCount, FirstPath.normalizedBound, vectorCountBound,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have hn : D.n D.m = D.n D.m - 1 + 1 := (Nat.sub_add_cancel (D.n_pos D.m)).symm
  conv_lhs => rw [hn]
  ring

/-- The improvement is strict, including at the trivial twist. -/
theorem square_prod_diagonalColumnCount_lt (ϑ : D.MFoldTwist) :
    (∏ j ∈ range D.m, diagonalColumnCount j ϑ) ^ 2 < FirstPath.normalizedBound ϑ := by
  rw [uniform_eq_square_mul, prod_diagonalColumnCount]
  have hm := D.ten_thousand_le_m
  exact lt_mul_of_one_lt_right (pow_pos (pow_pos Fintype.card_pos _) _)
    (one_lt_pow₀ (LastPathComparison.one_lt_residue_card ϑ) (by omega))

end New.Data
