module

public import ExactDiagonalTransfer
public import New.Determinant.AuxiliaryForms.LastPath
import Mathlib.Tactic.Ring

/-!
# The number of edge tuples in the last period

The estimate on roots of unity for a single value and the number of tuples at which
we evaluate the datum are different factors. We now count the second factor exactly.
Each edge carries a rectangular matrix. On each half of the last path its dimensions
are two consecutive terms of an arithmetic progression.
-/

@[expose] public section

noncomputable section

namespace New.Data.LastPathCount

open Fintype Finset Matrix

variable {P : Parameters} {D : Data P}

/-- The matrix assigned to an edge has one coordinate per pair of basis elements
of the two endpoint spaces. -/
def entries (D : Data P) (e : GridNode × GridNode) : ℕ :=
  card (D.NodeIndex e.1) * card (D.NodeIndex e.2)

/-- Extending by zero does not identify different assignments on the selected edges. -/
theorem card_tuplesOn_eq (ϑ : D.MFoldTwist) (w : Finset (GridNode × GridNode)) :
    #(tuplesOn ϑ w) = card (gridModulus ϑ).ResidueRing ^ (∑ e ∈ w, entries D e) := by
  classical
  have h : #(tuplesOn ϑ w) = card (∀ e : w, EdgeMatrix ϑ e) := by
    simpa using sum_tuplesOn w (fun _ : EdgeTuple ϑ ↦ (1 : ℕ))
  rw [h, Fintype.card_pi, ← Finset.sum_attach, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [card_congr Matrix.of.symm, card_fun, card_fun, ← pow_mul]
  rfl

/-- Number of entries in a chain of matrices with ranks `a, a + d, …, a + m * d`. -/
def rowEntries (a d m : ℕ) : ℕ := ∑ j ∈ range m, (a + j * d) * (a + (j + 1) * d)

/-- Summing consecutive products gives a cubic polynomial without division in ℕ. -/
theorem rowEntries_eq (a d m : ℕ) :
    3 * rowEntries a d m + m * d ^ 2 = m * (3 * a ^ 2 + 3 * a * (m * d) + (m * d) ^ 2) := by
  induction m with
  | zero => simp [rowEntries]
  | succ m ih =>
    have h : rowEntries a d (m + 1) =
        rowEntries a d m + (a + m * d) * (a + (m + 1) * d) :=
      sum_range_succ _ m
    rw [h]
    calc
      _ = 3 * rowEntries a d m + m * d ^ 2 +
          (3 * (a + m * d) * (a + (m + 1) * d) + d ^ 2) := by ring
      _ = _ := by rw [ih]; ring

theorem three_mul_rowEntries_le {a d m n : ℕ} (ha : a ≤ n) (hd : m * d ≤ n) :
    3 * rowEntries a d m + m * d ^ 2 ≤ 7 * m * n ^ 2 := by
  rw [rowEntries_eq]
  calc
    _ ≤ m * (3 * n ^ 2 + 3 * n * n + n ^ 2) := by gcongr
    _ = _ := by ring

/-- The two starting ranks are `n - 1` and `n - m`. -/
lemma rank_false (D : Data P) (j : ℕ) :
    card (D.GridIndex false j D.m) = D.n D.m - 1 + j * D.t := by
  have := D.r_add_one
  simp only [card_gridIndex, Bool.toNat_false, add_zero, Nat.sub_zero, n, mul_add, mul_one]
  omega

lemma rank_true (D : Data P) (j : ℕ) :
    card (D.GridIndex true j D.m) = D.k + D.m * D.t + j * (D.t + 1) := by
  have := D.r_add_one
  have h : D.m * (D.t - 1) + D.m = D.m * D.t := by
    have ht : 1 ≤ D.t := D.t_odd.pos
    simpa only [mul_add, mul_one] using congrArg (D.m * ·) (Nat.sub_add_cancel ht)
  simp only [card_gridIndex, Bool.toNat_true]
  omega

/-- The total number of matrix entries on the two rows of the last path. -/
def totalEntries (D : Data P) : ℕ :=
  rowEntries (D.n D.m - 1) D.t D.m + rowEntries (D.k + D.m * D.t) (D.t + 1) D.m

/-- Exact cardinality of the domain of the finite sum, including tuples with zero weight. -/
theorem card_last (ϑ : D.MFoldTwist) :
    #(tuplesOn ϑ (TwoGridPath.last D.m).edges) =
      card (gridModulus ϑ).ResidueRing ^ totalEntries D := by
  have h_inj (z : Bool) : Set.InjOn (fun j ↦ rowEdge z j D.m) (range D.m) := by simp [Set.InjOn]
  rw [card_tuplesOn_eq, edges_last, sum_union (by simp [disjoint_left]),
    sum_image (h_inj false), sum_image (h_inj true)]
  simp only [entries, rowEdge, NodeIndex, rank_false, rank_true, totalEntries, rowEntries]

/-- Each row contributes at most `7m n ^ 2 / 3`, with the displayed error terms to spare. -/
theorem totalEntries_le (D : Data P) :
    3 * totalEntries D + D.m * (D.t ^ 2 + (D.t + 1) ^ 2) ≤ 14 * D.m * D.n D.m ^ 2 := by
  have h : D.n D.m = D.k + D.m * D.t + D.m := by rw [n, mul_add, mul_one, add_assoc]
  have h₀ := three_mul_rowEntries_le (Nat.sub_le (D.n D.m) 1)
    (show D.m * D.t ≤ D.n D.m by omega)
  have h₁ := three_mul_rowEntries_le (show D.k + D.m * D.t ≤ D.n D.m by omega)
    (show D.m * (D.t + 1) ≤ D.n D.m by rw [n]; omega)
  calc
    _ = 3 * rowEntries (D.n D.m - 1) D.t D.m + D.m * D.t ^ 2 +
        (3 * rowEntries (D.k + D.m * D.t) (D.t + 1) D.m + D.m * (D.t + 1) ^ 2) := by
      unfold totalEntries
      ring
    _ ≤ _ := (Nat.add_le_add h₀ h₁).trans_eq (by ring)

/-- The quadratic error in the row estimate pays for the entire diagonal.
Here `m ≤ r + 1`, `t = 5r` and `n - 1 = r + mt`. -/
lemma columnLength_lt (D : Data P) : 3 * (D.n D.m - 1) < D.t ^ 2 + (D.t + 1) ^ 2 := by
  have hr := D.r_add_one
  have hm : D.m ≤ D.r + 1 := by omega
  have hn : D.n D.m - 1 = D.r + D.m * D.t := by
    rw [n, mul_add, mul_one]
    omega
  rw [hn]
  calc
    _ ≤ 3 * (D.r + (D.r + 1) * D.t) := by gcongr
    _ < _ := by
      unfold New.Data.t
      nlinarith only [Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) D.r]

/-- Simultaneously account for the column sums and all tuples of edge matrices. -/
theorem combined_entries_lt (D : Data P) :
    3 * (D.m * (D.n D.m - 1) + totalEntries D) < 14 * D.m * D.n D.m ^ 2 := by
  have hm := D.ten_thousand_le_m
  calc
    _ = 3 * totalEntries D + D.m * (3 * (D.n D.m - 1)) := by ring
    _ < _ := lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (columnLength_lt D) (by omega)) _)
      (totalEntries_le D)

/-- Original rectangular bound, before multiplying by the class numbers. -/
def previous (ϑ : D.MFoldTwist) : ℕ :=
  LastPathComparison.previous ϑ * edgeMatrixCountBound ϑ ^ (2 * D.m)

/-- Count the actual edge tuples and use the normalized datum and diagonal ranks. -/
def refined (ϑ : D.MFoldTwist) : ℕ :=
  card (gridModulus ϑ).ResidueRing ^ (D.m * (D.n D.m - 1)) *
    #(tuplesOn ϑ (TwoGridPath.last D.m).edges)

theorem refined_cube_lt (ϑ : D.MFoldTwist) :
    refined ϑ ^ 3 < card (gridModulus ϑ).ResidueRing ^ (14 * D.m * D.n D.m ^ 2) := by
  rw [refined, card_last, ← pow_add, ← pow_mul, mul_comm _ 3]
  exact Nat.pow_lt_pow_right (LastPathComparison.one_lt_residue_card ϑ) (combined_entries_lt D)

/-- The comparison concerns the coefficient before the common class-number product.
Both bounds allow all edge tuples, including those on which the datum vanishes. -/
theorem refined_pow_lt (ϑ : D.MFoldTwist) : refined ϑ ^ 24 < previous ϑ ^ 7 := by
  simp only [refined, previous, LastPathComparison.previous, edgeMatrixCountBound,
    vectorCountBound, card_last, ← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right (LastPathComparison.one_lt_residue_card ϑ)
  calc
    _ = 8 * (3 * (D.m * (D.n D.m - 1) + totalEntries D)) := by ring
    _ < 8 * (14 * D.m * D.n D.m ^ 2) :=
      Nat.mul_lt_mul_of_pos_left (combined_entries_lt D) (by decide)
    _ ≤ 8 * (14 * D.m * D.n D.m ^ 2) + 7 * (2 * D.n D.m * D.m ^ 2) := Nat.le_add_right _ _
    _ = _ := by ring

end New.Data.LastPathCount
