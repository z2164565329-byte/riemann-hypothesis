module

public import LastPathTuples
import Lib.Weil.CompactLift.DefiniteThetaLift

/-!
# A bound for all the terms in the last period before the class numbers

First expose the exact tuple factor in the class sum, then combine it with the
uniform-in-the-twist construction of the period and the rank calculation.

The class integral argument is adapted from New/Determinant/AuxiliaryForms/LastPath.lean
of the readable edition (copyright 2026 Anthropic, PBC, Apache License 2.0).
-/

@[expose] public section

noncomputable section

namespace New.Data.LastPathCount

open MeasureTheory Fintype Function Exchange Finset Space Matrix Submodule
open LevelPlaces.LevelForm Rows Subgroup Pointwise TensorChain

variable {P : Parameters} {D : Data P}

seal Finset.univ in
/-- Let `Ψ` be a path datum whose values are sums of at most `N` roots of unity, and let the forms
`y` have the levels at the outer ends. Let `σ` be a homomorphism from `ℂ` to a normed field. Let
`IsReached z j g v` be a property of a vector `v` at a finite point `g` of the node `(z, j, m)`,
such as membership in a set that contains all vectors reached by the lifts: it holds at `j = 0` for
the values of the two forms and is preserved by the kernels. Suppose that `‖σ (M * a)‖ ≤ R`, for a
fixed number `M`, for each pairing `a` of vectors with this property at corresponding points `g` and
`lastPathBlockPoint g` of `Y^m_m` and `Ỹ^m_m`.

Then the sum `Ξ = lastPathPeriod Ψ y` over the last path is a sum of numbers with this bound. The
number of summands is `N` times the number of edge tuples times the product of the class numbers
(`StdClasses`) of the `2 * m + 1` levels that occur. -/
theorem lastPathPeriod_mem_smul_norm_le {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    (IsReached : ∀ (z : Bool) (j : ℕ), Gf D.E (D.LastPathIndex z j) → D.LastPathVector z j → Prop)
    {F : Type*} {M : ℂ} {R : ℝ} [NormedField F] (σ : ℂ →+* F)
    (h_step : ∀ (S : EdgeTuple ϑ) (z : Bool), ∀ j < D.m, ∀ (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j), IsReached z j g v →
      IsReached z (j + 1) h ((lastPathKernel ϑ z j).jetMap
        ((lastPathKernel ϑ z j).ω (g, h) (lastPathEdgeDatum S z j)) v))
    (h_start : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      IsReached z 0 g ((D.lastPathToAlgForm z (y z)).val g))
    (h_bound : ∀ {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m}, IsReached false D.m g v' →
      IsReached true D.m (lastPathBlockPoint ϑ g) v →
      ‖σ (M * D.lastPathPairing v' v)‖ ≤ R) :
    lastPathPeriod Ψ y ∈
      (N * #(tuplesOn ϑ (TwoGridPath.last D.m).edges) *
        ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat), Nat.card (StdClasses (lastPathLevel ϑ z j))) •
        {a : ℂ | ‖σ (M * a)‖ ≤ R} := by
  -- The sum against `Ψ` is invariant under the levels, so the last integral and both chains of
  -- lifts are plain sums over classes. Each term is a sum over the tuples `S` of pairings of
  -- reached vectors, with coefficients `Ψ S`.
  let classes (z : Bool) : ℕ := ∏ j ∈ range D.m, Nat.card (StdClasses (lastPathLevel ϑ z j))
  have h_count : ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
      Nat.card (StdClasses (lastPathLevel ϑ z j)) =
        classes true * classes false * Nat.card (StdClasses (lastPathLevel ϑ false D.m)) := by
    simp [classes, prod_range_succ, mul_assoc]
  rw [lastPathPeriod_eq_classIntegral, h_count, mul_nsmul, mul_nsmul, mul_nsmul, mul_nsmul]
  -- As `Ψ S` is a sum of at most `N` roots of unity, each tuple gives `N` numbers with the bound.
  refine classIntegral_mem_nsmul (classAut_lastPathLevel_eq_bot false le_rfl) ?_ fun g ↦
    hΨ.sum_lastPathPairing_lastPathChain_mem_nsmul hy IsReached h_step h_start g
      fun hv' hv ↦ hΨ.sum_mul_mem_nsmul σ fun S hS ↦ h_bound (hv' S hS) (hv S hS)
  -- The integrand is right invariant under the level of `Y^m_m`.
  rintro _ ⟨u, hu, rfl⟩ g
  exact hΨ.sum_lastPathPairing_mul_level hy hu g

/-- One choice of the last data works for all twists with the original period ratios.
The coefficient multiplying the class numbers in the sum above has 24th power strictly
below the seventh power of the corresponding old bound. -/
theorem exists_counted_last_period (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ (N : D.MFoldTwist → ℕ) (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ),
      (∀ ϑ, IsPathDatum (N ϑ) (TwoGridPath.last D.m).edges (Ψ ϑ) ∧
        (N ϑ * #(tuplesOn ϑ (TwoGridPath.last D.m).edges)) ^ 24 < previous ϑ ^ 7) ∧
      ∃ (β : ℂ) (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          stdLevelIndex (D.levelY ϑ D.m) *
              ∫ x : New.G D.E (D.signsY D.m),
                y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            β * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y' φ.val) / c ϑ) := by
  obtain ⟨c, hc, Ψ, hΨ, hperiod⟩ := ExactDiagonal.exists_exact_last_period D
  exact ⟨c, hc, fun ϑ ↦ card (gridModulus ϑ).ResidueRing ^ (D.m * (D.n D.m - 1)),
    Ψ, fun ϑ ↦ ⟨hΨ ϑ, refined_pow_lt ϑ⟩, hperiod⟩

end New.Data.LastPathCount
