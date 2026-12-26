module

public import ExactDiagonalCount
import New.Determinant.Exchange.OneSquare

/-!
# A last period with the actual column sizes

We keep the sizes of the column spaces in the Fourier sums all the way through
the induction on paths. Together with normalization this gives a bound of
`q ^ (m * (n - 1))` on the number of roots of unity in a value.

The transfer and pairing arguments are adapted from DiagonalTurns.lean and
SpanningForms.lean in New/Determinant/AuxiliaryForms of the readable edition
(copyright 2026 Anthropic, PBC, Apache License 2.0).
-/

@[expose] public section

noncomputable section

namespace New.Data.ExactDiagonal

open MeasureTheory Fintype Function Exchange Finset Space Matrix Submodule
open LevelPlaces.LevelForm Rows FirstPath

variable {P : Parameters} {D : Data P} {j : ℕ}

/-- One turn on the diagonal, at `j < m`. There are numbers `c ϑ ≠ 0` of absolute value
`turnRatio j j ϑ` up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`,
such that the following holds for all pairs `q` of monotone paths from `(0, m)` to `(j, j + 1)`, one
in each grid. Path data `Ψ'` on `downPath q` give path data `Ψ` on `rightPath q`, with the bound for
the number of roots of unity in a value multiplied by the actual column count at
`(j, j)`. Proportionality Ψ ∝ Ξ on the new path gives Ψ' ∝ Ξ / c on the old one. -/
lemma exists_transfersPeriods_diagonal (hj : j < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ) (D.turnRatio j j) ∧
      ∀ q : Bool → GridPath 0 D.m j (j + 1),
        TransfersPeriods (downPath q) (rightPath q) (diagonalColumnCount j) c := by
  -- Reverse the line and exchange on the square, between two seesaws.
  obtain ⟨κ, σ, c, hc, h_law⟩ := exists_squareLaw_grid_hasAbsUpToNormPower false hj hj
  obtain ⟨τ, ψ, c_line, h_norm, h_line⟩ := D.exists_columnLineKernel_eq j
  refine ⟨c / c_line, ?_, fun q N Ψ' hΨ' ↦ ?_⟩
  · have h_inv : D.HasAbsUpToNormPower (fun ϑ ↦ (c_line ϑ : ℂ)⁻¹) 1 :=
      .of_norm_sq_eq_mul_card_zpow _ 1 (card (D.GridIndex false (j + 1) j))
        (by simpa [field, eq_comm] using h_norm)
    simpa [div_eq_mul_inv, Pi.mul_def] using hc.mul h_inv
  have h_exists_matched (ϑ : D.MFoldTwist) : ∃ Ψ : EdgeTuple ϑ → ℂ,
      IsPathDatum (diagonalColumnCount j ϑ * N ϑ) (rightPath q).edges Ψ ∧
      ∀ S v', AreMatched ⊤ σ ((D.diagonalCorner j).char ϑ)
        (fun X ↦ Ψ ((D.diagonalCorner j).newTuple S X v'))
        ((D.diagonalCorner j).columnFourier (ψ ϑ) (Ψ' ϑ) S v') := by
    simp only [edges_downPath, edges_rightPath] at hΨ' ⊢
    exact (isTurn_diagonalCorner hj q ϑ).exists_isPathDatum (hΨ' ϑ) σ (ψ ϑ)
  choose Ψ hΨ h_match using h_exists_matched
  refine ⟨Ψ, hΨ, fun Ξ hΞ ↦ isProportional_of_columnPeriod hj fun z p ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hΞ.exists_rowPeriod_eq_mul hj z (τ p)
  simp only [← char_diagonalCorner] at h_law
  refine ⟨κ * β, fun x ↦ ?_⟩
  calc columnPeriod hj q Ψ' z p x
    _ = c_line x.1 * (κ / c x.1 * rowPeriod hj q Ψ z (τ p) x) :=
      columnPeriod_eq_mul_rowPeriod hj q (fun v ↦ h_line x.1 v p) (h_law x.1) (h_match x.1) z
    _ = κ * β * (Ξ x / (c / c_line) x.1) := by simp [hβ, Units.val_div_eq_div_val, field]

/-- A turn at `(i, j)` transfers periods with a factor `c ϑ` of absolute value `turnRatio i j ϑ`
up to a constant and a power of the norm of the twist modulus. Off the diagonal the bound for
the number of roots of unity in a value is unchanged. On the diagonal we sum over columns,
multiplying the bound by the cardinality of the column space at this turn. -/
theorem exists_transfersPeriods_of_turn {j i : ℕ} (hi : i < D.m) (hj : j < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ) (D.turnRatio i j) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn (i, j) Γ →
        TransfersPeriods Γ' Γ (if i = j then diagonalColumnCount j else 1) c := by
  obtain hij | rfl | hij := lt_trichotomy i j
  · rw [ite_eq_right hij.ne]
    exact exists_transfersPeriods_off_diagonal false hij hj
  · rw [ite_eq_left rfl]
    obtain ⟨c, hc, h_transfer⟩ := ExactDiagonal.exists_transfersPeriods_diagonal hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    obtain ⟨q, rfl, rfl⟩ := h_turn.exists_eq_down_and_eq_right
    exact h_transfer q
  · rw [ite_eq_right hij.ne']
    exact exists_transfersPeriods_off_diagonal true hij hi

/-- Path data `Ψ'` on the first path give data `Ψ` on the last such that `Ψ ∝ Ξ` implies
`Ψ' ∝ Ξ / c`. The absolute value of `c ϑ` is the product of `turnRatio i j ϑ` over all `m ^ 2`
squares, up to a constant and a power of the norm of the twist modulus. Only the `m` diagonal
turns contribute to the bound for the number of roots of unity in a value. -/
theorem exists_transfersPeriods_first_last (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ s ∈ range D.m ×ˢ range D.m, D.turnRatio s.1 s.2) ∧
    TransfersPeriods (.first D.m) (.last D.m) (∏ j ∈ range D.m, diagonalColumnCount j) c := by
  let k (s : ℕ × ℕ) : D.MFoldTwist → ℕ :=
    if s.1 = s.2 then diagonalColumnCount s.2 else 1
  have h_turn (s : ℕ × ℕ) (hs : s ∈ range D.m ×ˢ range D.m) : ∃ c : D.MFoldTwist → ℂˣ,
      D.HasAbsUpToNormPower (fun ϑ ↦ c ϑ) (D.turnRatio s.1 s.2) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn s Γ → TransfersPeriods Γ' Γ (k s) c :=
    ExactDiagonal.exists_transfersPeriods_of_turn (mem_range.1 (mem_product.1 hs).1)
      (mem_range.1 (mem_product.1 hs).2)
  choose! c hc h_transfer using h_turn
  refine ⟨∏ s ∈ range D.m ×ˢ range D.m, c s, ?_, ?_⟩
  · simpa only [Finset.prod_fn, Finset.prod_apply, Units.coe_prod] using HasAbsUpToNormPower.prod hc
  have h_count : (∏ s ∈ range D.m ×ˢ range D.m, k s) =
      ∏ j ∈ range D.m, diagonalColumnCount j := by
    unfold k
    rw [← prod_filter, ← diag_eq_filter, prod_diag]
  rw [← h_count]
  apply TwoGridPath.turn_induction
    (motive := fun Γ T ↦ TransfersPeriods Γ (.last D.m) (∏ s ∈ T, k s) (∏ s ∈ T, c s))
  · simpa using TransfersPeriods.refl (.last D.m)
  · intro Γ' s Γ T hΓ hs ih
    rw [prod_insert hs, prod_insert hs]
    exact (h_transfer s hΓ.mem_product Γ' Γ hΓ).trans ih

/-- Pairing against the chain of lifts uses a last-path datum with at most
`q ^ (m * (n - 1))` roots per value. The scalar `β` and the surjective restriction
`r` are independent of the twist. All `m ^ 2` period ratios are retained. -/
theorem exists_exact_last_period (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist,
        IsPathDatum (card (gridModulus ϑ).ResidueRing ^ (D.m * (D.n D.m - 1)))
          (TwoGridPath.last D.m).edges (Ψ ϑ)) ∧
      ∃ (β : ℂ) (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          stdLevelIndex (D.levelY ϑ D.m) *
              ∫ x : New.G D.E (D.signsY D.m),
                y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            β * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y' φ.val) / c ϑ) := by
  obtain ⟨α, hα⟩ := exists_normalized_period D
  obtain ⟨g, r, hr, honto⟩ := D.exists_isFlatRestriction_range_eq_top
  obtain ⟨c, hc, ht⟩ := ExactDiagonal.exists_transfersPeriods_first_last D
  obtain ⟨Ψ, hΨ, hback⟩ := ht (fun _ ↦ 1) normalized isPathDatum_normalized
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ∀ x : D.PeriodTriple, gridPeriod (.first D.m) normalized g x =
      β * ((lastPathPeriod (Ψ x.1) fun z ↦ z.rec x.2.1 x.2.2) / triangleGLCard false x.1 D.m /
        c x.1) :=
    hback _ (D.isProportional_lastPathPeriod Ψ) g
  rw [prod_product' (range D.m) (range D.m) D.turnRatio] at hc
  refine ⟨c, hc, Ψ, fun ϑ ↦ ?_, α * β, r, honto, fun ϑ y' φ ↦ ?_⟩
  · simpa only [mul_one, Finset.prod_apply, prod_diagonalColumnCount] using hΨ ϑ
  have he : triangleGLCard false ϑ D.m = stdLevelIndex (D.levelY ϑ D.m) :=
    LevelPlaces.card_GL_levelModulus (D.Y D.m) (D.levelPlaces ϑ)
  rw [hr.integral_lowerChainUpTo, hα, hβ, ← he]
  field [show (triangleGLCard false ϑ D.m : ℂ) ≠ 0 from Nat.cast_ne_zero.2 Fintype.card_ne_zero]

end New.Data.ExactDiagonal
