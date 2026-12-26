module

public import New.Determinant.AuxiliaryForms.SpanningForms
import New.Determinant.Chain.Moduli
import New.UpperBound.Objects.LiftChains
import Mathlib.Tactic.Ring

/-!
# Quantifying the saving in the last-path bound

This is a companion to leanprover-community/riemann-hypothesis#21072.
The earlier bound used one uniform rank for all the matrices in the grids.
The new bound keeps the actual cardinality of the coset families. This lets
us use the rank at each individual node when comparing the two bounds.

Write `m` for the length of a column, `n` for the final rank, `q` for the
cardinality of the residue ring and `K = q ^ (2 * n)`. For every twist,
the twelfth power of the new bound is strictly below the earlier bound.
This concerns the upper bounds on the numbers of roots of unity.
-/

@[expose] public section

noncomputable section

open New New.Data Matrix Finset Fintype

namespace LastPathComparison

variable {P : Parameters} {D : Data P}

/-- The value of `lastPathBound` at the base revision cd18123470. -/
def previous (ϑ : D.MFoldTwist) : ℕ :=
  vectorCountBound ϑ ^ D.m ^ 2 * edgeMatrixCountBound ϑ ^ (2 * D.m)

/-- The rank at step `i` is bounded by `a + i * t` with `2 * a ≤ t`.
The square of this midpoint bound is controlled by a difference of cubes:
`3 * (2 * i + 1) ^ 2 + 1 = 4 * ((i + 1) ^ 3 - i ^ 3)`. -/
theorem sum_squares_le {a t : ℕ} (ha : 2 * a ≤ t) (m : ℕ) :
    12 * (∑ i ∈ range m, (a + i * t) ^ 2) + m * t ^ 2 ≤ 4 * m ^ 3 * t ^ 2 := by
  induction m with
  | zero => simp
  | succ j ih =>
    have h : 2 * (a + j * t) ≤ (2 * j + 1) * t := by
      rw [mul_add, add_mul, one_mul, mul_assoc]
      omega
    rw [sum_range_succ]
    calc
      _ = (12 * (∑ i ∈ range j, (a + i * t) ^ 2) + j * t ^ 2) +
          3 * (2 * (a + j * t)) ^ 2 + t ^ 2 := by ring
      _ ≤ 4 * j ^ 3 * t ^ 2 + 3 * ((2 * j + 1) * t) ^ 2 + t ^ 2 :=
        Nat.add_le_add_right (Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) _
      _ = _ := by ring

/-- An upper bound for the number of matrix entries along a single first column. -/
def columnEntries (D : Data P) : ℕ :=
  ∑ i ∈ range D.m, (D.r + 1 + i * D.t) ^ 2

theorem three_mul_columnEntries_le (D : Data P) :
    3 * columnEntries D ≤ D.m * D.n D.m ^ 2 := by
  have ha : 2 * (D.r + 1) ≤ D.t := by
    have hm := D.ten_thousand_le_m
    have hr := D.r_add_one
    unfold New.Data.t
    omega
  have h : 12 * columnEntries D + D.m * D.t ^ 2 ≤ 4 * D.m ^ 3 * D.t ^ 2 :=
    sum_squares_le ha D.m
  have hn : D.m * D.t ≤ D.n D.m := by rw [n, mul_add, mul_one]; omega
  have h' : D.m ^ 3 * D.t ^ 2 ≤ D.m * D.n D.m ^ 2 := by
    rw [show D.m ^ 3 * D.t ^ 2 = D.m * (D.m * D.t) ^ 2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
  rw [mul_assoc 4] at h
  omega

/-- Bound each factor in the cardinality of the dependent product separately.
Both first columns have rank at most `r + 1 + i * t` at step `i`. -/
theorem card_levelCosets_le_sum (ϑ : D.MFoldTwist) :
    card (LevelCosets ϑ) ≤ card (gridModulus ϑ).ResidueRing ^ (2 * columnEntries D) := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ p : Bool × Fin D.m, card (gridModulus ϑ).ResidueRing ^
        (D.r + 1 + p.2.val * D.t) ^ 2 := by
      refine Finset.prod_le_prod fun ⟨z, i⟩ _ ↦ ?_
      have hr : card (D.NodeIndex (z, 0, i)) ≤ D.r + 1 + i.val * D.t := by
        change card (D.GridIndex z 0 i) ≤ _
        rw [D.card_gridIndex, zero_mul, add_zero]
        exact Nat.add_le_add (Nat.add_le_add_left z.toNat_le _)
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      calc
        _ ≤ card (GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing) :=
          card_le_of_surjective _ QuotientGroup.mk_surjective
        _ ≤ card (Matrix (D.NodeIndex (z, 0, i)) (D.NodeIndex (z, 0, i))
            (gridModulus ϑ).ResidueRing) := card_le_of_injective _ Units.val_injective
        _ ≤ _ := card_matrix_le_of_rank_le hr hr
    _ = _ := by
      rw [prod_pow_eq_pow_sum, Fintype.sum_prod_type, Fintype.sum_bool, two_mul, columnEntries,
        ← Fin.sum_univ_eq_sum_range]

/-- The level already has a prime divisor, even for the trivial twist. -/
theorem one_lt_residue_card (ϑ : D.MFoldTwist) :
    1 < card (gridModulus ϑ).ResidueRing := by
  have hM : 1 < D.M :=
    (D.levelPrime_prime 0).one_lt.trans_le (Nat.le_mul_of_pos_right _ (D.levelPrime_prime 1).pos)
  have hf : 0 < D.f := Fintype.card_pos
  have h : 0 < card (gridModulus ϑ).ResidueRing := Fintype.card_pos
  rw [gridModulus, card_residueRing_twistModulus, prod_q_chosenPlace] at h ⊢
  exact (one_lt_pow₀ (one_lt_pow₀ hM hf.ne') (NeZero.ne D.natB)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h))

/-- The first columns save a factor of twelve in the exponent. The diagonal
contributes strictly less than a twelfth of its old exponent when `12 < m`. -/
theorem compare_powers {q n m s : ℕ} (hq : 1 < q) (hn : 0 < n) (hm : 12 < m)
    (hs : 3 * s ≤ m * n ^ 2) :
    ((q ^ (2 * n)) ^ m * q ^ (2 * s)) ^ 12 <
      (q ^ (2 * n)) ^ m ^ 2 * (q ^ (2 * n) ^ 2) ^ (2 * m) := by
  have ht : 12 * m < m ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right hm (by omega)
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right hq
  calc
    _ = 2 * n * (12 * m) + 8 * (3 * s) := by ring
    _ < 2 * n * m ^ 2 + 8 * (m * n ^ 2) :=
      Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos (by decide) hn))
        (Nat.mul_le_mul_left _ hs)
    _ = _ := by ring

/-- Strict comparison of the two last-path bounds in the types of the project. -/
theorem twelfth_power_lt (ϑ : D.MFoldTwist) : lastPathBound ϑ ^ 12 < previous ϑ := by
  refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left
    (vectorCountBound ϑ ^ D.m) (card_levelCosets_le_sum ϑ)) 12) ?_
  exact compare_powers (one_lt_residue_card ϑ) (D.n_pos D.m)
    (lt_of_lt_of_le (by decide) D.ten_thousand_le_m) (three_mul_columnEntries_le D)

end LastPathComparison
