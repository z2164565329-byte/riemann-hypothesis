module

public import New.Determinant.AuxiliaryForms.FirstPathMultiplicity
import Mathlib.RingTheory.Coprime.Lemmas
import New.Determinant.Chain.Moduli

/-!
# Independence of the multiplicity from the twist

At the common corner the two reductions together detect the full matrix.
Away from that corner only one of the two moduli occurs at each node.
-/

@[expose] public section

noncomputable section

namespace New.Data.FirstPath

open Function Matrix Fintype Finset Exchange Rows
open scoped Classical

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist}

/-- The chosen places are disjoint from those of the twist. Consequently the
two triangle ideals intersect in the grid ideal. -/
theorem inf_triangles (ϑ : D.MFoldTwist) :
    (triangleModulus false ϑ).ideal ⊓ (triangleModulus true ϑ).ideal =
      (gridModulus ϑ).ideal := by
  refine le_antisymm ?_ (le_inf (gridModulus_ideal_le_triangleModulus_ideal ϑ false)
    (gridModulus_ideal_le_triangleModulus_ideal ϑ true))
  let M : Ideal (NumberField.RingOfIntegers D.E) :=
    ∏ i : (k : Fin 2) × D.ChosenPlace k, (D.chosenPlace i).asIdeal
  let Q : Ideal (NumberField.RingOfIntegers D.E) := ∏ w : ϑ.Q, w.val.asIdeal
  have h : IsCoprime M Q := by
    refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
    exact (D.chosenPlace i).isCoprime_of_ne j.val
      ((D.levelPlaces ϑ).apart.injective.ne (show Sum.inl i ≠ Sum.inr j by simp))
  change M ^ 1 * Q ⊓ (M ^ D.natB * 1) ≤ M ^ D.natB * Q
  rw [mul_one, Ideal.mul_eq_inf_of_isCoprime (h.pow_left (m := D.natB))]
  exact le_inf inf_le_right (inf_le_left.trans Ideal.mul_le_right)

/-- An element of the grid ring is determined by its images in both triangles. -/
theorem joint_reduction {x y : (gridModulus ϑ).ResidueRing}
    (hf : reduceToTriangle ϑ false x = reduceToTriangle ϑ false y)
    (ht : reduceToTriangle ϑ true x = reduceToTriangle ϑ true y) : x = y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  rw [← inf_triangles, Ideal.mem_inf]
  exact ⟨Ideal.Quotient.eq.mp hf, Ideal.Quotient.eq.mp ht⟩

/-- At the common corner the upper matrix is the lower one with a trivial
block appended. The two stabilizer conditions force the lower matrix to be one. -/
theorem corner_eq_one {g : GL (D.NodeIndex (false, 0, 0)) (gridModulus ϑ).ResidueRing}
    (hf : g.map (reduceToTriangle ϑ false) = 1)
    (ht : (blockInlGL (D.gridDiagEquiv 0) g).map (reduceToTriangle ϑ true) = 1) :
    g = 1 := by
  apply Units.ext
  ext i j
  apply joint_reduction
  · have h := congrArg (fun k ↦ k.val i j) hf
    simpa [GeneralLinearGroup.val_map_apply, Matrix.one_apply] using h
  · have h := congrArg (fun k ↦ k.val (Sum.inl i) (Sum.inl j)) ht
    change reduceToTriangle ϑ true (g.val i j) =
      (1 : Matrix (D.GridIndex false 0 0 ⊕ Unit) (D.GridIndex false 0 0 ⊕ Unit)
        (triangleModulus true ϑ).ResidueRing)
        (Sum.inl i) (Sum.inl j) at h
    simpa [Matrix.one_apply] using h

/-- One component of a family of level cosets. -/
abbrev Component (ϑ : D.MFoldTwist) (p : Bool × Fin D.m) :=
  GL (D.NodeIndex (p.1, 0, p.2)) (gridModulus ϑ).ResidueRing ⧸ nodeLevel ϑ (p.1, 0, p.2)

/-- At index zero the upper coset does not act and the lower representative must
be the identity. At positive indices each representative must reduce to one. -/
def Allowed (p : Bool × Fin D.m) (u : Component ϑ p) : Prop :=
  if p.2.val = 0 then p.1 = true ∨ u.out = 1
  else u.out.map (reduceToTriangle ϑ p.1) = 1

private theorem family_entry (x : LevelCosets ϑ) (z : Bool) {i : ℕ} (hi : i < D.m)
    (h : ((z, 0, i) : GridNode) ≠ (true, 0, 0)) :
    x.family (z, 0, i) = (x (z, ⟨i, hi⟩)).out := by
  rw [LevelCosets.family, update_of_ne h]
  change (if e : i < D.m then (x (z, ⟨i, e⟩)).out
    else (1 : GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing)) = _
  rw [dite_eq_left hi]

private theorem family_corner (x : LevelCosets ϑ) :
    x.family (true, 0, 0) = blockInlGL (D.gridDiagEquiv 0) (x.family (false, 0, 0)) := by
  simp [LevelCosets.family]

theorem stabilizes_iff (x : LevelCosets ϑ) :
    Stabilizes x ↔ ∀ p, Allowed p (x p) := by
  constructor
  · rintro h ⟨z, i, hi⟩
    by_cases hi0 : i = 0
    · subst i
      have ht := h true 0 (Nat.zero_le _)
      rw [family_corner] at ht
      have hf := corner_eq_one (h false 0 (Nat.zero_le _)) ht
      rw [family_entry x false hi (by simp)] at hf
      cases z <;> simp [Allowed, hf]
    · have e := h z i hi.le
      rw [family_entry x z hi (by simp [hi0])] at e
      simpa [Allowed, hi0] using e
  · intro h z i hi
    obtain rfl | hi := hi.eq_or_lt
    · rw [family_end, map_one]
    by_cases hi0 : i = 0
    · subst i
      have hf : (x (false, ⟨0, hi⟩)).out = 1 := by
        simpa [Allowed] using h (false, ⟨0, hi⟩)
      have e := (family_entry x false hi (by simp)).trans hf
      cases z
      · rw [e, map_one]
      · rw [family_corner, e, map_one, map_one]
    · rw [family_entry x z hi (by simp [hi0])]
      simpa [Allowed, hi0] using h (z, ⟨i, hi⟩)

/-- The multiplicity factors into independent counts at the nodes. -/
theorem multiplicity_eq_prod (ϑ : D.MFoldTwist) :
    multiplicity ϑ = ∏ p : Bool × Fin D.m, card {u : Component ϑ p // Allowed p u} := by
  rw [multiplicity, ← Fintype.card_subtype, ← Fintype.card_pi]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun x ↦ stabilizes_iff x).trans
    Equiv.subtypePiEquivPi)

private def count (ϑ : D.MFoldTwist) (p : Bool × Fin D.m) :=
  card {u : Component ϑ p // Allowed p u}

private theorem out_mem_iff {G : Type} [Group G] {H : Subgroup G} (u : G ⧸ H) :
    u.out ∈ H ↔ u = QuotientGroup.mk (1 : G) := by
  have h : (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk u.out ↔
      (1 : G)⁻¹ * u.out ∈ H := QuotientGroup.eq
  rw [QuotientGroup.out_eq', inv_one, one_mul] at h
  exact h.symm.trans eq_comm

/-- The upper corner contributes all cosets at the fixed level. Every other
upper node contributes just the identity coset. -/
private theorem count_upper (ϑ : D.MFoldTwist) (i : Fin D.m) :
    count ϑ (true, i) = if i.val = 0 then
        card (GL (D.GridIndex true 0 i) (gridModulus (1 : D.MFoldTwist)).ResidueRing)
      else 1 := by
  unfold count
  split
  next hi =>
    have h (u : Component ϑ (true, i)) : Allowed (true, i) u ↔ True := by simp [Allowed, hi]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype_true]
    apply Nat.cast_injective (R := ℂ)
    have e := levelIndex_eq_card_GL_untwisted (ϑ := ϑ) (a := 0) (b := i) (Or.inl rfl)
    rw [levelIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card] at e
    exact e
  next hi =>
    let e : Component ϑ (true, i) := QuotientGroup.mk 1
    have h (u : Component ϑ (true, i)) : Allowed (true, i) u ↔ u = e := by
      change Allowed _ u ↔ u = QuotientGroup.mk 1
      rw [← out_mem_iff]
      simp [Allowed, hi, nodeLevel]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype_eq]

private theorem count_lower_zero (ϑ : D.MFoldTwist) (i : Fin D.m) (hi : i.val = 0) :
    count ϑ (false, i) = 1 := by
  let e : Component ϑ (false, i) := QuotientGroup.mk 1
  have h (u : Component ϑ (false, i)) : Allowed (false, i) u ↔ u = e := by
    change Allowed _ u ↔ u = QuotientGroup.mk 1
    rw [← out_mem_iff]
    simp [Allowed, hi, nodeLevel]
  rw [count, Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype_eq]

/-- At a positive lower node the level is trivial, so one counts the kernel of
reduction to the triangle. Reduction is onto by lifting to the integral group. -/
private theorem count_lower_mul (ϑ : D.MFoldTwist) (i : Fin D.m) (hi : i.val ≠ 0) :
    (D.triangleGLCard false ϑ i : ℂ) * count ϑ (false, i) = levelIndex ϑ false 0 i := by
  let π := GeneralLinearGroup.map (n := D.GridIndex false 0 i) (reduceToTriangle ϑ false)
  have hπ : π.range = ⊤ := by
    refine MonoidHom.range_eq_top.mpr fun y ↦ ?_
    obtain ⟨k, rfl⟩ := Rows.reductionGL_surjective y
    exact ⟨(gridModulus ϑ).reductionGL k, Units.ext Modulus.factor_reductionGL⟩
  let e : Component ϑ (false, i) ≃ GL (D.GridIndex false 0 i) (gridModulus ϑ).ResidueRing :=
    QuotientGroup.quotientBot.toEquiv
  have he (u : Component ϑ (false, i)) : Allowed (false, i) u ↔ e u ∈ π.ker := by
    have hu : e u = u.out := (congrArg e (QuotientGroup.out_eq' u).symm).trans
      (QuotientGroup.quotientBot_mk u.out)
    rw [hu]
    simp [Allowed, hi, π]
  have hc : count ϑ (false, i) = Nat.card π.ker := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquiv e he)
  have h := π.ker.index_mul_card
  rw [Subgroup.index_ker, hπ, Subgroup.card_top, Nat.card_eq_fintype_card] at h
  rw [hc, ← Nat.cast_mul, levelIndex]
  exact congrArg Nat.cast (h.trans Subgroup.index_bot.symm)

/-- For a lower node at positive index the ratio of the two group orders is
independent of the twist, since both moduli include the same twist primes. -/
private theorem count_lower (ϑ : D.MFoldTwist) (i : Fin D.m) :
    count ϑ (false, i) = count (1 : D.MFoldTwist) (false, i) := by
  by_cases hi : i.val = 0
  · rw [count_lower_zero _ _ hi, count_lower_zero _ _ hi]
  obtain ⟨c, hc⟩ := D.exists_triangleGLCard_eq_mul_levelIndex i
  have h (ξ : D.MFoldTwist) : c * count ξ (false, i) = 1 := by
    have hn : levelIndex ξ false 0 i ≠ 0 := by
      rw [levelIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply mul_left_cancel₀ hn
    rw [← mul_assoc, mul_comm _ c, ← hc ξ, count_lower_mul ξ i hi, mul_one]
  have hn : c ≠ 0 := left_ne_zero_of_mul ((h ϑ).symm ▸ one_ne_zero)
  exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ hn ((h ϑ).trans (h 1).symm))

/-- A single multiplicity works for all twists and can therefore be absorbed
in the constant in the period formula. -/
theorem multiplicity_eq_one_twist (ϑ : D.MFoldTwist) :
    multiplicity ϑ = multiplicity (1 : D.MFoldTwist) := by
  rw [multiplicity_eq_prod, multiplicity_eq_prod]
  refine prod_congr rfl fun ⟨z, i⟩ _ ↦ ?_
  change count ϑ (z, i) = count 1 (z, i)
  cases z
  · exact count_lower ϑ i
  · rw [count_upper, count_upper]

/-- The constant relating the normalized first period to the transposed lifts
is uniform over all twists. -/
theorem exists_normalized_period (D : Data P) :
    ∃ α : ℂ, ∀ (ϑ : D.MFoldTwist) (g : GInf D.E (D.gridSigns true 0 0 0))
      (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m),
      diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
          (D.transposedChain 1 true 0 φ) =
        α * gridPeriod (.first D.m) normalized g (ϑ, y', φ) := by
  obtain ⟨C, hC⟩ := exists_diagonalPeriodForm_transposedChain_eq (D := D)
  refine ⟨C * multiplicity (1 : D.MFoldTwist), fun ϑ g y' φ ↦ ?_⟩
  rw [hC, mul_assoc, ← multiplicity_eq_one_twist ϑ]
  exact congrArg (C * ·) (mul_gridPeriod g (ϑ, y', φ)).symm

end New.Data.FirstPath
