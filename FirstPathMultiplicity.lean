module

public import New.Determinant.AuxiliaryForms.GridFirstColumns

/-!
# Multiplicity on the first path

Along either first column the terminal change of basis is the identity.
Working backwards, a reduced standard inclusion determines the preceding
change of basis uniquely. Thus the nonzero summands at a standard tuple
come from a fixed set of coset families. Equivariance makes their character
weights trivial whenever the sum is nonzero.
-/

@[expose] public section

noncomputable section

namespace New.Data.FirstPath

open Function Matrix Fintype Finset Exchange Rows

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist}

/-- All the first-column matrices reduce to the standard inclusions. -/
def Standard (S : EdgeTuple ϑ) : Prop :=
  ∀ (z : Bool) (i : ℕ), i < D.m →
    (S (columnEdge z 0 i)).map (reduceToTriangle ϑ z) =
      inclMatrix (triangleModulus z ϑ).ResidueRing .inl

/-- The two reductions in this condition use different moduli. At the common
corner the upper change of basis is the lower one extended by the identity. -/
def Stabilizes (x : LevelCosets ϑ) : Prop :=
  ∀ (z : Bool) (i : ℕ), i ≤ D.m →
    (x.family (z, 0, i)).map (reduceToTriangle ϑ z) = 1

theorem standard_of_ne {S : EdgeTuple ϑ} (hS : firstPointDatum S ≠ 0) : Standard S := by
  intro z i hi
  have hz : columnPointDatum z 0 S ≠ 0 := by
    cases z
    · exact left_ne_zero_of_mul hS
    · exact right_ne_zero_of_mul hS
  exact Pi.support_single_subset (prod_ne_zero_iff.1 hz i (mem_Ico.mpr ⟨Nat.zero_le _, hi⟩))

theorem eq_one_of_standard {S : EdgeTuple ϑ} (hS : Standard S) : firstPointDatum S = 1 := by
  have hc (z : Bool) : columnPointDatum z 0 S = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    exact (congrArg (pointDatum (triangleModulus z ϑ).ResidueRing)
      (hS z i (mem_Ico.mp hi).2)).trans (Pi.single_eq_same _ _)
  rw [firstPointDatum, hc, hc, one_mul]

theorem family_end (x : LevelCosets ϑ) (z : Bool) : x.family (z, 0, D.m) = 1 := by
  have hm : D.m ≠ 0 := by have := D.ten_thousand_le_m; omega
  have h : ((z, 0, D.m) : GridNode) ≠ (true, 0, 0) :=
    fun e ↦ hm (congrArg (fun p : GridNode ↦ p.2.2) e)
  rw [LevelCosets.family, update_of_ne h]
  simp [LevelCosets.out]

theorem admissible (x : LevelCosets ϑ) : IsAdmissibleFamily x.family := by
  refine ⟨fun z ↦ ?_, fun a ↦ ?_⟩
  · rw [family_end]
    exact Subgroup.one_mem _
  · cases a with
    | zero => simp [LevelCosets.family]
    | succ a =>
      have e (z : Bool) : x.family (z, a + 1, a + 1) = 1 := by
        simp [LevelCosets.family, LevelCosets.out]
      rw [e, e, map_one]

theorem map_action (g : NodeFamily ϑ) (S : EdgeTuple ϑ) (z : Bool) (i : ℕ) :
    ((tupleAction g S) (columnEdge z 0 i)).map (reduceToTriangle ϑ z) =
      (((g (z, 0, i + 1)).map (reduceToTriangle ϑ z))⁻¹).val *
        (S (columnEdge z 0 i)).map (reduceToTriangle ϑ z) *
          ((g (z, 0, i)).map (reduceToTriangle ϑ z)).val := by
  simp [tupleAction, columnEdge, Matrix.map_mul, -coe_units_inv,
    ← GeneralLinearGroup.val_map_apply]

/-- Start at the fixed endpoint and cancel each inclusion by its transpose. -/
theorem standard_action_iff {S : EdgeTuple ϑ} (hS : Standard S) (x : LevelCosets ϑ) :
    Standard (tupleAction x.family S) ↔ Stabilizes x := by
  constructor
  · intro h z i hi
    induction hi using Nat.decreasingInduction with
    | self => rw [family_end, map_one]
    | of_succ i hi ih =>
      have e := h z i hi
      rw [map_action, ih, inv_one, Units.val_one, Matrix.one_mul, hS z i hi] at e
      let f : D.NodeIndex (z, 0, i) ↪ D.NodeIndex (z, 0, i + 1) := .inl
      have e' := congrArg (fun M ↦ (inclMatrix (triangleModulus z ϑ).ResidueRing f)ᵀ * M) e
      erw [← Matrix.mul_assoc, inclMatrix_transpose_mul_self f, Matrix.one_mul] at e'
      exact Units.ext e'
  · intro hx z i hi
    rw [map_action, hx z (i + 1) hi, hx z i hi.le, inv_one, Units.val_one,
      Units.val_one, Matrix.one_mul, Matrix.mul_one, hS z i hi]


open scoped Classical

/-- The number of coset families preserving the standard tuple after reduction. -/
def multiplicity (ϑ : D.MFoldTwist) : ℕ :=
  #{x : LevelCosets ϑ | Stabilizes x}

private def weightSum (ϑ : D.MFoldTwist) : ℂ :=
  ∑ x : LevelCosets ϑ with Stabilizes x, edgeCharProd x.family (TwoGridPath.first D.m).edges

/-- All standard tuples see the same sum of characters. -/
private theorem at_standard {S : EdgeTuple ϑ} (hS : Standard S) :
    firstPathDatum ϑ S = weightSum ϑ := by
  have h (x : LevelCosets ϑ) : firstPointDatum (tupleAction x.family S) =
      if Stabilizes x then 1 else 0 := by
    split
    · exact eq_one_of_standard ((standard_action_iff hS x).2 ‹_›)
    · by_contra hne
      exact ‹¬Stabilizes x› ((standard_action_iff hS x).1 (standard_of_ne hne))
  simp only [firstPathDatum, h, mul_ite, mul_one, mul_zero, ← sum_filter, weightSum]

/-- At a standard tuple with nonzero value, every stabilizing weight is one.
Indeed the translated tuple is still standard, so the weight fixes a nonzero scalar. -/
theorem eq_multiplicity_of_standard {S : EdgeTuple ϑ} (hS : Standard S)
    (hne : firstPathDatum ϑ S ≠ 0) : firstPathDatum ϑ S = (multiplicity ϑ : ℂ) := by
  have hw (x : LevelCosets ϑ) (hx : x ∈ univ.filter Stabilizes) :
      edgeCharProd x.family (TwoGridPath.first D.m).edges = 1 := by
    have ht := (standard_action_iff hS x).2 (mem_filter.mp hx).2
    have hinv := firstPathDatum_invariant (admissible x) S
    rw [at_standard ht, ← at_standard hS] at hinv
    exact mul_right_cancel₀ hne (hinv.trans (one_mul _).symm)
  rw [at_standard hS, weightSum, sum_congr rfl hw, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- A nonzero value on the first path is the same positive multiplicity times
one root of unity. Choose any translate of the point datum contributing to it. -/
theorem nonzero_value {S : EdgeTuple ϑ} (hne : firstPathDatum ϑ S ≠ 0) :
    ∃ u : ℂ, IsOfFinOrder u ∧ firstPathDatum ϑ S = u * multiplicity ϑ := by
  have h := hne
  rw [firstPathDatum] at h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  have ht := standard_of_ne (right_ne_zero_of_mul hx)
  have e := firstPathDatum_invariant (admissible x) S
  have hnt : firstPathDatum ϑ (tupleAction x.family S) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at e
    exact hne e.symm
  rw [eq_multiplicity_of_standard ht hnt] at e
  exact ⟨_, isOfFinOrder_edgeCharProd _ _, e.symm⟩

/-- Divide the datum by the multiplicity of the standard tuple. -/
def normalized (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) : ℂ :=
  firstPathDatum ϑ S / multiplicity ϑ

theorem mul_normalized (S : EdgeTuple ϑ) :
    (multiplicity ϑ : ℂ) * normalized ϑ S = firstPathDatum ϑ S := by
  by_cases hz : firstPathDatum ϑ S = 0
  · simp [normalized, hz]
  obtain ⟨u, -, hu⟩ := nonzero_value hz
  have hm : (multiplicity ϑ : ℂ) ≠ 0 := right_ne_zero_of_mul (hu ▸ hz)
  rw [normalized, mul_div_cancel₀ _ hm]

/-- The first path admits a datum with at most one root of unity in each value. -/
theorem isPathDatum_normalized (ϑ : D.MFoldTwist) :
    IsPathDatum 1 (TwoGridPath.first D.m).edges (normalized ϑ) where
  dependsOn S T h := by rw [normalized, normalized, (isPathDatum_firstPathDatum ϑ).dependsOn h]
  invariant g hg S := by
    rw [normalized, normalized, ← mul_div_assoc, firstPathDatum_invariant hg]
  hasLeftInv S h := (isPathDatum_firstPathDatum ϑ).hasLeftInv S fun hz ↦
    h (by simp [normalized, hz])
  isSumOfRootsOfUnity S := by
    by_cases hz : firstPathDatum ϑ S = 0
    · rw [normalized, hz, zero_div]
      exact .zero
    obtain ⟨u, hroot, hu⟩ := nonzero_value hz
    have hm : (multiplicity ϑ : ℂ) ≠ 0 := right_ne_zero_of_mul (hu ▸ hz)
    rw [normalized, hu, mul_div_cancel_right₀ _ hm]
    exact .of_isOfFinOrder hroot

/-- Restoring the multiplicity recovers the original period exactly. -/
theorem mul_gridPeriod (g : GInf D.E (D.gridSigns true 0 0 0)) (x : D.PeriodTriple) :
    (multiplicity x.1 : ℂ) * gridPeriod (.first D.m) normalized g x =
      gridPeriod (.first D.m) firstPathDatum g x := by
  simp only [gridPeriod, mul_sum, ← mul_assoc, mul_normalized]

end New.Data.FirstPath
