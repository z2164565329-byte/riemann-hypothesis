module

public import FirstPathTwists
public import LastPathComparison
public import New.Determinant.AuxiliaryForms.FirstPath
public import New.Determinant.AuxiliaryForms.DiagonalTurns

/-!
# A last-path period with no initial coset factor

We use the same restriction and turn ratios as the readable edition of
the Riemann hypothesis proof. The first path now starts with one root
of unity per value. The resulting bound on the last path is `K ^ m`.

The period statement and the final level-index calculation are adapted
from New/Determinant/AuxiliaryForms/SpanningForms.lean in the readable
edition (copyright 2026 Anthropic, PBC, Apache License 2.0).
-/

@[expose] public section

noncomputable section

namespace New.Data.FirstPath

open Matrix Fintype Submodule LevelPlaces.LevelForm Space Rows Finset MeasureTheory

variable {P : Parameters} {D : Data P}

/-- The root count after normalizing the first path and summing over the
columns of the diagonal turns. -/
abbrev normalizedBound (ϑ : D.MFoldTwist) := vectorCountBound ϑ ^ D.m

/-- The original bound, expressed exactly as a power of the normalized bound. -/
theorem previous_eq_pow (ϑ : D.MFoldTwist) :
    LastPathComparison.previous ϑ = normalizedBound ϑ ^ (D.m + 4 * D.n D.m) := by
  simp only [LastPathComparison.previous, normalizedBound, vectorCountBound,
    edgeMatrixCountBound, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- Even the `m`-th power of the normalized count lies below the original bound. -/
theorem pow_m_lt_previous (ϑ : D.MFoldTwist) :
    normalizedBound ϑ ^ D.m < LastPathComparison.previous ϑ := by
  have hn := D.n_pos D.m
  have hm := D.ten_thousand_le_m
  have h : 1 < normalizedBound ϑ :=
    one_lt_pow₀ (one_lt_pow₀ (LastPathComparison.one_lt_residue_card ϑ)
      (show 2 * D.n D.m ≠ 0 by omega)) (show D.m ≠ 0 by omega)
  rw [previous_eq_pow]
  exact Nat.pow_lt_pow_right h (by omega)

/-- Pairing against the chain of lifts uses a last-path datum with at most
`K ^ m` roots per value. The scalar `β` and the surjective restriction `r`
are independent of the twist. All `m ^ 2` period ratios are retained. -/
theorem exists_normalized_last_period (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist, IsPathDatum (normalizedBound ϑ) (TwoGridPath.last D.m).edges (Ψ ϑ)) ∧
      ∃ (β : ℂ) (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          stdLevelIndex (D.levelY ϑ D.m) *
              ∫ x : New.G D.E (D.signsY D.m),
                y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            β * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y' φ.val) / c ϑ) := by
  obtain ⟨α, hα⟩ := exists_normalized_period D
  obtain ⟨g, r, hr, honto⟩ := D.exists_isFlatRestriction_range_eq_top
  obtain ⟨c, hc, ht⟩ := D.exists_transfersPeriods_first_last
  obtain ⟨Ψ, hΨ, hback⟩ := ht (fun _ ↦ 1) normalized isPathDatum_normalized
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ∀ x : D.PeriodTriple, gridPeriod (.first D.m) normalized g x =
      β * ((lastPathPeriod (Ψ x.1) fun z ↦ z.rec x.2.1 x.2.2) / triangleGLCard false x.1 D.m /
        c x.1) :=
    hback _ (D.isProportional_lastPathPeriod Ψ) g
  rw [prod_product' (range D.m) (range D.m) D.turnRatio] at hc
  refine ⟨c, hc, Ψ, fun ϑ ↦ ?_, α * β, r, honto, fun ϑ y' φ ↦ ?_⟩
  · simpa only [mul_one, Pi.pow_apply] using hΨ ϑ
  have he : triangleGLCard false ϑ D.m = stdLevelIndex (D.levelY ϑ D.m) :=
    LevelPlaces.card_GL_levelModulus (D.Y D.m) (D.levelPlaces ϑ)
  rw [hr.integral_lowerChainUpTo, hα, hβ, ← he]
  field [show (triangleGLCard false ϑ D.m : ℂ) ≠ 0 from Nat.cast_ne_zero.2 Fintype.card_ne_zero]

end New.Data.FirstPath
