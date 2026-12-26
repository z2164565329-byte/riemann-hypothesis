module

public import New.Reduction.IntegralTargetForms
public import New.Determinant.AuxiliaryForms.Turns
public import New.Reduction.PrimeSums
import New.Congruences.FitTwistsExist
import New.Determinant.AuxiliaryForms.SpanningForms
import New.OneLift.LiftVolumeHeight
import New.UpperBound.Size.ArchimedeanSize

/-!
# Theorem C: integral forms are long

The main result `New.Data.integral_forms_long` bounds from below the covolume plus twice the index
of a family of target forms that spans almost all of the target. The target forms are a twisted
lattice, and the bound follows from `New.TwistedLattice.covolume_add_index_nonneg` with four inputs:
auxiliary forms that complete a family to a basis, a family of twists `ξ_ι`, the injectivity of the
lifts `Θ_ξ`, and the height of `Z(1) / Z(ξ_ι)`.

`New.Congruences.FitTwistsExist` supplies regular twists, `New.OneLift.LiftVolumeHeight` bounds
the single-lift ratios, and `New.Determinant.Chain.NormOfChain` factors the long-chain ratio.
The auxiliary forms pay only for the missing dimensions; the resulting completion cost is
kept explicit in `integral_forms_long_with_completion_cost`. The sharper auxiliary forms give
`integral_forms_long_of_completion_fraction` for families missing up to a fraction
`log² b / (4 x^5 b)` of the target. At the smaller deficit used for greedy selection,
`integral_forms_long_at_selection_scale` saves another factor of `log b` in the error.

In comments, `d` is the dimension `D.targetDim` of the target `D.targetForms`, the space of good
forms on `Y₀ = D.spaceY 0`. The letters `x, x₁, b, a, m, k, t, f` are the numbers `D.x`, `D.x₁`, …
of the data `D`; inequalities between them come from `New.Data.le_of_hasLogBound`.

Notions from other files:
* `D.targetLattice`: the target forms as a twisted lattice, with the lifts `Θ_ξ = D.Θ ξ` indexed by
  the `m`-fold twists `ξ`; the modulus `Q(ξ)` has norm `ξ.normQ`.
* `D.chainDeterminant ξ` is `Z(ξ) = det (Θ_ξ* Θ_ξ)`, and `D.liftDeterminant ξ j` is `Z_j(ξ ^ j)`,
  the same determinant for the `j`-th single lift.
* `HeightLe y c`: the family `y` of complex numbers, one for each pair `ι` of a prime `l` and an
  isomorphism `ℂ ≃ ℚ̄_l` (`PrimePadicIso`), has height at most `c`. Both are Tau Ceti's.
* `D.HasSmallRatios θ`: the `m`-fold twists `ξ_ι = θ ι` have `Nm Q(ξ_ι)` prime to the prime of `ι`
  and inverse ratios of Hecke values of height at most `x₁`.
-/

@[expose] public section

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {P : Parameters} {D : Data P}

/-! ### Auxiliary forms -/

variable (D) in
/-- A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its
lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift
`D.Θ 1 y` has squared norm at most `exp (2 x₁² b²)`. -/
structure IsAuxiliaryForm (γ : D.MFoldTwist → ℂ) (y : D.targetForms) : Prop where
  /-- The form `γ ϑ • Θ_ϑ y` is integral at `ι : ℂ ≃ ℚ̄_l` whenever the norm `ϑ.normQ` of the
  modulus of `ϑ` is prime to `l = ι.1`. -/
  smul_lift_mem_integralForms (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    (hϑ : Nat.Coprime ι.prime ϑ.normQ) : γ ϑ • D.Θ ϑ y ∈ integralForms ι.place
  /-- The conjugate of `Θ₁ y` by each automorphism `σ` of `ℂ` has squared norm at most
  `exp (2 x₁² b²)`. -/
  normSqAt_lift_le (σ : ℂ ≃+* ℂ) : (D.Θ 1 y).normSqAt σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2)

/-- If a family of nonzero complex scalars `scalar ϑ` has modulus agreeing with the double product
of `D.turnRatio i j` up to a half-integer power of `ϑ.normQ`, then the normalised scalars
`scalar ϑ / scalar 1` have norm `(ϑ.normQ : ℝ) ^ (e / 2 : ℝ)` times that double product for some
integer `e`. -/
private lemma exists_norm_div_eq_prod_turnRatio {scalar : D.MFoldTwist → ℂˣ}
    (h_modulus : D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ scalar ϑ)
      (∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j)) :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      ‖(scalar ϑ / scalar 1 : ℂ)‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ := by
  set F : D.MFoldTwist → ℝ := ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j
  have hF (ϑ : D.MFoldTwist) :
      F ϑ = ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ := by
    simp only [F, Finset.prod_apply]
  have hF_one : F 1 = 1 := by
    rw [hF]
    exact prod_eq_one fun i hi ↦ prod_eq_one fun j hj ↦
      (isRamifiedRatio_turnRatio (mem_range.1 hi) (mem_range.1 hj)).apply_one
  have hF_nonneg (ϑ : D.MFoldTwist) : 0 ≤ F ϑ := by
    rw [hF]
    exact prod_nonneg fun i hi ↦ prod_nonneg fun j hj ↦
      (isRamifiedRatio_turnRatio (mem_range.1 hi) (mem_range.1 hj)).nonneg ϑ
  obtain ⟨e, he⟩ := h_modulus.exists_norm_div_eq hF_one hF_nonneg (scalar 1).ne_zero
  exact ⟨e, fun ϑ ↦ (he ϑ).trans (by rw [hF])⟩

/-- A bound for the logarithm of the squared norm after projection to the target. -/
noncomputable def auxiliaryNormExponent (D : Data P) : ℝ := 2 * D.x ^ 17 * D.logB ^ 2 * D.b ^ 2

/-- The fraction of dimensions that can be completed at this cost while keeping
one copy of `f a log⁴ b` for the completion and the remaining scalar height. -/
noncomputable def completionFraction (D : Data P) : ℝ := D.logB ^ 2 / (4 * D.x ^ 5 * D.b)

lemma auxiliaryNormExponent_lt (D : Data P) :
    D.auxiliaryNormExponent < 2 * D.x₁ ^ 2 * D.b ^ 2 := by
  unfold auxiliaryNormExponent
  exact D.lt_of_hasLogBound

lemma four_div_sq_lt_completionFraction (D : Data P) :
    4 / D.b ^ 2 < D.completionFraction := by
  unfold completionFraction
  exact D.lt_of_hasLogBound


variable (D) in
/-- **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists
`ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to
the power `e / 2` times the numbers `D.turnRatio i j ϑ` for `0 ≤ i, j < m`, and the space
`D.targetForms` is spanned by the forms `y` that are auxiliary for `γ`: each lift `γ ϑ • D.Θ ϑ y` is
integral at the primes not dividing `ϑ.normQ`, and every conjugate of `D.Θ 1 y` has squared norm at
most `exp (2 x^17 log²(b) b²)`. -/
theorem exists_span_isAuxiliaryForm_eq_top :
    ∃ (e : ℤ) (γ : D.MFoldTwist → ℂ),
      (∀ ϑ : D.MFoldTwist, γ ϑ ≠ 0) ∧
      γ 1 = 1 ∧
      (∀ ϑ : D.MFoldTwist, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ) ∧
      span ℂ {y : D.targetForms | D.IsAuxiliaryForm γ y ∧
        ∀ σ : ℂ ≃+* ℂ, (D.Θ 1 y).normSqAt σ ≤ exp D.auxiliaryNormExponent} = ⊤ := by
  -- Apply `D.goodProjTranslate 1`, a multiple of the projection to the target, to the spanning
  -- forms on `Y₀` with short lifts. The lifts stay integral, and the logarithms of their squared
  -- norms are at most `x ^ 99 + x ^ 17 log²(b) b²`.
  obtain ⟨scalar, h_modulus, h_span⟩ := D.exists_span_short_lifts_eq_top_log_sq
  obtain ⟨e, hγ_norm⟩ := exists_norm_div_eq_prod_turnRatio h_modulus
  refine ⟨e, fun ϑ ↦ scalar ϑ / scalar 1,
    fun ϑ ↦ div_ne_zero (scalar ϑ).ne_zero (scalar 1).ne_zero, div_self (scalar 1).ne_zero,
    hγ_norm, ?_⟩
  -- The projection is onto, so it maps a spanning set to a spanning set.
  have h_onto : Submodule.map (D.goodProjTranslate 1) ⊤ = ⊤ := by
    simp [range_smul, NeZero.ne, End.one_eq_id]
  rw [← h_span, ← span_image] at h_onto
  refine eq_top_mono (span_mono ?_) h_onto
  rintro _ ⟨ψ, ⟨h_int, h_short⟩, rfl⟩
  have h_exponent_le : D.x ^ 99 + D.x ^ 17 * D.logB ^ 2 * D.b ^ 2 ≤
      D.auxiliaryNormExponent := by
    have h : D.x ^ 99 ≤ D.x ^ 17 * D.logB ^ 2 * D.b ^ 2 := D.le_of_hasLogBound
    unfold auxiliaryNormExponent
    linarith only [h]
  have h_norm (σ : ℂ ≃+* ℂ) :
      (D.Θ 1 (D.goodProjTranslate 1 ψ)).normSqAt σ ≤ exp D.auxiliaryNormExponent :=
    (normSqAt_goodProjTranslate_le (h_short σ)).trans (exp_le_exp.2 h_exponent_le)
  refine ⟨⟨fun ι ϑ hϑ ↦ ?_, fun σ ↦ (h_norm σ).trans ?_⟩, h_norm⟩
  · exact goodProjTranslate_mem_integralForms ι.place (h_int ϑ ι.prime ι.place hϑ) 1
  · exact exp_le_exp.mpr (auxiliaryNormExponent_lt D).le


/-- Let `ξ_ι = θ ι` be a family of `m`-fold twists, one for each `ι : ℂ ≃ ℚ̄_l`. Assume the family
has small ratios: `Nm Q(ξ_ι) = (θ ι).normQ` is prime to `l`, and the inverse ratios of Hecke
L-values have height at most `x₁`. Let `e` be an integer. Then the inverse of the product of
`Nm Q(ξ_ι) ^ (e / 2)` and the `m²` numbers `D.turnRatio i j ξ_ι` (for `i, j < m`) has height at most
`m² t x₁`. -/
lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (e : ℤ) :
    HeightLe (fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j (θ ι) : ℝ) : ℂ)⁻¹)
      (D.m * D.m * (D.t * D.x₁)) := by
  refine (hθ.heightLe_inv_rpow_mul_prod e isRamifiedRatio_turnRatio_of_mem).mono
    (le_of_eq (by simp)) fun ι ↦ le_of_eq ?_
  rw [prod_product]

/-- Each auxiliary form costs at most `3 x^17 log²(b) b²`. After multiplication by
the missing fraction, three quarters of the error suffice because `x^11 ≤ f`. -/
lemma completionFraction_cost_le (D : Data P) :
    D.b + D.completionFraction * (D.auxiliaryNormExponent + D.b) ≤
      D.f * D.a * D.logB ^ 4 := by
  have hb : D.b ≤ D.f * D.a * D.logB ^ 4 / 4 := D.le_of_hasLogBound
  have hf : D.x ^ 11 ≤ (D.f : ℝ) := by
    have h : D.HasLogLower D.f (11 * D.logX + 0) := inferInstance
    rw [add_zero] at h
    exact (HasLogBound.le_exp D).trans (D.hasLogLower_iff.mp h)
  have hcost : D.auxiliaryNormExponent + D.b ≤ 3 * D.x ^ 17 * D.logB ^ 2 * D.b ^ 2 := by
    have h : D.b ≤ D.x ^ 17 * D.logB ^ 2 * D.b ^ 2 := D.le_of_hasLogBound
    unfold auxiliaryNormExponent
    linarith only [h]
  have hfrac : 0 ≤ D.completionFraction := by unfold completionFraction; positivity
  calc
    _ ≤ D.f * D.a * D.logB ^ 4 / 4 +
        D.completionFraction * (3 * D.x ^ 17 * D.logB ^ 2 * D.b ^ 2) := by gcongr
    _ = D.f * D.a * D.logB ^ 4 / 4 + 3 / 4 * D.x ^ 11 * D.a * D.logB ^ 4 := by
      rw [completionFraction, D.cast_a]
      field
    _ ≤ D.f * D.a * D.logB ^ 4 / 4 + 3 / 4 * D.f * D.a * D.logB ^ 4 := by gcongr
    _ = _ := by ring

/-- Absorb the scalar height and a completion of at most a fraction `p` of
the dimensions using a single per-dimension estimate. -/
lemma mul_completion_cost_le {n p E : ℝ} (hn : (1 - p) * D.targetDim ≤ n)
    (h : D.b + p * (D.auxiliaryNormExponent + D.b) ≤ E) :
    D.targetDim * D.b + (D.targetDim - n) * (D.auxiliaryNormExponent + D.b) ≤ D.targetDim * E := by
  have h_few : D.targetDim - n ≤ p * D.targetDim := by linarith only [hn]
  have h_nonneg : 0 ≤ D.auxiliaryNormExponent + D.b := by unfold auxiliaryNormExponent; positivity
  calc
    _ ≤ D.targetDim * D.b + p * D.targetDim * (D.auxiliaryNormExponent + D.b) := by gcongr
    _ = D.targetDim * (D.b + p * (D.auxiliaryNormExponent + D.b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h D.targetDim.cast_nonneg

/-! ### The inverse ratio -/

variable (D) in
/-- **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each
prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family
`Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (10 f a log³ b / m - k D.directionAmount)`. -/
theorem exists_hasSmallRatios_heightLe_liftDeterminant_div :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ ∀ j ∈ Icc 1 D.m,
      HeightLe (fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
        (D.targetDim * (10 * D.errorUnit / D.m - D.k * D.directionAmount)) := by
  -- Every regular family serves.
  obtain ⟨θ, hθ⟩ := exists_isRegularFamily D
  refine ⟨θ, hθ.toHasSmallRatios, fun j hj ↦ ?_⟩
  have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_budget : D.k * (10 * D.denominatorBudget) = 10 * D.errorUnit / D.m := by
    rw [denominatorBudget, errorUnit]
    field_simp
  rw [← h_budget, ← mul_sub]
  exact heightLe_liftDeterminant_ratio_ten hθ ⟨j, mem_Icc.1 hj⟩

variable (D) in
/-- The inverted factorisation of the Gram determinant `D.chainDeterminant ϑ` of the lift `D.Θ ϑ`:
for an integer `e` independent of the `m`-fold twist `ϑ`, the quotient
`D.chainDeterminant 1 / D.chainDeterminant ϑ` is the product of the same quotients for the Gram
determinants `D.liftDeterminant` of the single lifts, times the `D.targetDim`-th power of the
inverse of a scalar. The scalar is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2`,
times the numbers `D.quotientRatio i j ϑ` for `1 ≤ i < j ≤ m`, each the product of `D.t` ratios of
Hecke L-values of the character `D.untwistedLiftChar j / D.untwistedLiftChar i` at `ϑ ^ (j - i)`;
the characters `D.untwistedLiftChar j` of `U(1)(𝔸)` are those of the lifts at the trivial twist. -/
lemma exists_chainDeterminant_one_div_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant 1 / D.chainDeterminant ϑ =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ)⁻¹ ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j / D.liftDeterminant ϑ j := by
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq
  refine ⟨e, fun ϑ ↦ ?_⟩
  obtain ⟨-, -, h_ratio⟩ := h_factor ϑ
  rw [← inv_div, h_ratio, mul_inv, inv_pow, ← prod_inv_distrib]
  simp only [inv_div]

/-- Multiplying the `m` single-lift Gram determinant ratios
`D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j` over `1 ≤ j ≤ m` adds their height bounds,
giving height at most `D.targetDim * (10 * D.errorUnit - D.mainAmount)` since
`m k D.directionAmount = D.mainAmount`. -/
private lemma heightLe_prod_liftDeterminant_one_div {θ : PrimePadicIso → D.MFoldTwist}
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
        (D.targetDim * (10 * D.errorUnit / D.m - D.k * D.directionAmount))) :
    HeightLe
      (∏ j ∈ Icc 1 D.m, fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
      (D.targetDim * (10 * D.errorUnit - D.mainAmount)) := by
  have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  refine (TauCeti.PrimePadicIso.HeightLe.prod h_single).mono (le_of_eq ?_) fun _ ↦ le_rfl
  rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mainAmount]
  field_simp

/-- **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each
`ι : ℂ ≃ ℚ̄_l`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family
`D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quotients of Gram determinants of the `j`-th
single lift has height at most `d (10 f a log³ b / m - k D.directionAmount)`. Then the family
`Z(1) / Z(ξ_ι)` has height at most `d (b + 10 f a log³ b - D.mainAmount)`, where
`D.mainAmount = m k D.directionAmount`. -/
lemma heightLe_chainDeterminant_one_div {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
        (D.targetDim * (10 * D.errorUnit / D.m - D.k * D.directionAmount))) :
    HeightLe
      (fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι))
      (D.targetDim * (D.b + 10 * D.errorUnit - D.mainAmount)) := by
  -- Add the heights of the factors of `Z(1) / Z(ξ_ι)`.
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_one_div_eq
  let scalar (ϑ : D.MFoldTwist) : ℝ := (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  -- The power of `Nm Q` costs nothing, and each of the at most `m² t` inverse ratios of Hecke
  -- values costs `x₁`.
  have h_scalar : HeightLe (fun ι : PrimePadicIso ↦ (scalar (θ ι) : ℂ)⁻¹) D.b := by
    have h_cost : D.m * D.m * (D.t * D.x₁) ≤ D.b := D.le_of_hasLogBound
    exact (hθ.heightLe_inv_rpow_mul_prod_quotientRatio e).mono h_cost fun _ ↦ le_rfl
  refine ((h_scalar.pow D.targetDim).mul (heightLe_prod_liftDeterminant_one_div h_single)).mono
    (le_of_eq (by ring)) fun ι ↦ le_of_eq ?_
  rw [h_factor, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]

/-! ### The lower bound -/

section LowerBound

variable {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ} (hy : LinearIndependent ℂ y)
include hy

omit hy in
/-- Product-formula lower bound for a family `y` completed to a basis of `D.targetForms` by
auxiliary forms `z : Fin n' → D.targetForms` for `γ`: if `θ` has small ratios, the inverse
squared norms of `γ ∘ θ` have height at most `D.b`, and the twisted volume ratio
`volume 1 / volume (θ ι)` has height at most `H`, then
`0 ≤ c + 2 * δ + n' * (D.auxiliaryNormExponent + D.b) + H`. -/
private lemma covolume_add_index_nonneg_of_auxiliary_extension
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c)
    {θ : PrimePadicIso → D.MFoldTwist} (h_small_ratios : D.HasSmallRatios θ)
    {γ : D.MFoldTwist → ℂ} (hγ_ne : ∀ ϑ, γ ϑ ≠ 0)
    (h_auxiliary_scalar_height : HeightLe (fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹) D.b)
    {H : ℝ}
    (h_chain_ratio_height : HeightLe
      (fun ι : PrimePadicIso ↦ D.targetLattice.volume 1 / D.targetLattice.volume (θ ι)) H)
    {n' : ℕ} {z : Fin n' → D.targetForms}
    (hz : ∀ i : Fin n', D.IsAuxiliaryForm γ (z i) ∧
      ∀ σ : ℂ ≃+* ℂ, (D.Θ 1 (z i)).normSqAt σ ≤ exp D.auxiliaryNormExponent)
    (h_completed_indep : LinearIndependent ℂ (Sum.elim y z))
    (h_completed_card : D.targetDim = n + n') :
    0 ≤ c + 2 * δ + n' * (D.auxiliaryNormExponent + D.b) + H := by
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.prime ϑ.normQ) : γ ϑ • D.Θ ϑ (z i) ∈ integralForms ι.place :=
    (hz i).1.smul_lift_mem_integralForms ι ϑ hϑ
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt (z i) σ ≤ exp D.auxiliaryNormExponent :=
    (normSqAt_targetLattice (z i) σ).trans_le ((hz i).2 σ)
  -- Compare the Gram determinants for the local twists with the untwisted determinant.
  -- The product formula gives one inequality, including the cost of the completion.
  exact TwistedLattice.covolume_add_index_nonneg (injective_lift_targetLattice 1) h_completed_indep
    h_completed_card h_small_ratios.coprime
    (fun ι ↦ TwistedLattice.volume_ne_zero (injective_lift_targetLattice (θ ι)))
    hc hδ (γ := fun ι ↦ γ (θ ι)) (fun ι ↦ hγ_ne (θ ι))
    (fun ι i ↦ hz_int i ι (θ ι) (h_small_ratios.coprime ι))
    (fun ι i ↦ hz_int i ι.bar (θ ι) (h_small_ratios.coprime ι))
    hz_short h_auxiliary_scalar_height h_chain_ratio_height

omit hy in
/-- If `θ` has small ratios and `‖γ ϑ‖` is `(ϑ.normQ) ^ (e / 2)` times the product of the turn
ratios `D.turnRatio i j ϑ` over `i, j < D.m`, then the family `ι ↦ (‖γ (θ ι)‖ ^ 2)⁻¹` has height
at most `D.b`. -/
private lemma heightLe_inv_norm_sq_of_hasSmallRatios {θ : PrimePadicIso → D.MFoldTwist}
    (h_small_ratios : D.HasSmallRatios θ) {e : ℤ} {γ : D.MFoldTwist → ℂ}
    (hγ_norm : ∀ ϑ : D.MFoldTwist, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ) :
    HeightLe (fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹) D.b := by
  have h_cost : 2 * (D.m * D.m * (D.t * D.x₁)) ≤ D.b := D.le_of_hasLogBound
  refine ((h_small_ratios.heightLe_inv_rpow_mul_prod_turnRatio e).pow 2).mono (mod_cast h_cost)
    fun ι ↦ le_of_eq ?_
  rw [hγ_norm, Pi.pow_apply, inv_pow]

/-- The covolume bound with the cost of each of the `d - n` auxiliary forms made explicit.
Here `d = D.targetDim`, and every independent family with index at most `δ` and covolume at most
`c` can be completed using forms of cost at most `2 x^17 log²(b) b² + b` each. -/
theorem integral_forms_long_with_completion_cost
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 10 * D.errorUnit - D.b) ≤
      c + 2 * δ + ((D.targetDim : ℝ) - n) * (D.auxiliaryNormExponent + D.b) := by
  -- Choose local twists and complete `y` to a basis with auxiliary forms `z`. The number of
  -- added vectors is the codimension, which is the multiplier of the completion cost.
  obtain ⟨θ, h_small_ratios, h_single_lift_heights⟩ :=
    D.exists_hasSmallRatios_heightLe_liftDeterminant_div
  obtain ⟨e, γ, hγ_ne, -, hγ_norm, h_auxiliary_span⟩ := D.exists_span_isAuxiliaryForm_eq_top
  obtain ⟨n', z, hz, h_completed_indep, h_completed_card⟩ :=
    exists_extend_basis_of_span_eq_top hy h_auxiliary_span
  -- `|γ| ^ (-2)` is a power of `Nm Q` times `2 m² t` inverse ratios of Hecke values.
  have h_auxiliary_scalar_height :
      HeightLe (fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹) D.b :=
    heightLe_inv_norm_sq_of_hasSmallRatios h_small_ratios hγ_norm
  have h_chain_ratio_height : HeightLe
      (fun ι : PrimePadicIso ↦ D.targetLattice.volume 1 / D.targetLattice.volume (θ ι))
      (D.targetDim * (D.b + 10 * D.errorUnit - D.mainAmount)) :=
    heightLe_chainDeterminant_one_div h_small_ratios h_single_lift_heights
  have h_product_formula := covolume_add_index_nonneg_of_auxiliary_extension hδ hc h_small_ratios
    hγ_ne h_auxiliary_scalar_height h_chain_ratio_height hz h_completed_indep h_completed_card
  have h_dim : (D.targetDim : ℝ) = n + n' := mod_cast h_completed_card
  have h_missing_dimension : (n' : ℝ) = D.targetDim - n := by linarith
  rw [h_missing_dimension] at h_product_formula
  linarith

/-- **Theorem C at the greedy selection scale.** Stopping with at most
`2 d / (x^6 b)` dimensions to fill costs one error unit per dimension.
The single lifts contribute at most ten more. -/
theorem integral_forms_long_at_selection_scale
    (hn : (1 - 2 / (D.x ^ 6 * D.b)) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 11 * D.errorUnit) ≤ c + 2 * δ := by
  have h_long := integral_forms_long_with_completion_cost hy hδ hc
  have h_bound : D.b + 2 / (D.x ^ 6 * D.b) * (D.auxiliaryNormExponent + D.b) ≤ D.errorUnit := by
    unfold auxiliaryNormExponent errorUnit
    exact D.le_of_hasLogBound
  have h_completion := mul_completion_cost_le hn h_bound
  linarith only [h_long, h_completion]

/-- **Theorem C with a larger rank deficit.** The smaller norm bound allows
`d log² b / (4 x^5 b)` missing vectors. Completing them and bounding the remaining
scalar height together use at most one copy of `f a log⁴ b` per dimension.
The single lifts use at most one more copy. -/
theorem integral_forms_long_of_completion_fraction
    (hn : (1 - D.completionFraction) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 2 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  have h_long := integral_forms_long_with_completion_cost hy hδ hc
  have h_completion := mul_completion_cost_le hn (completionFraction_cost_le D)
  have h_single : 10 * D.errorUnit ≤ D.f * D.a * D.logB ^ 4 := D.le_of_hasLogBound
  linarith only [h_long, h_completion, mul_le_mul_of_nonneg_left h_single D.targetDim.cast_nonneg]

/-- **Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with
`n ≥ (1 - 4 / b²) d`. Suppose that `y` has index at most `δ`: there are `δ_l ≥ 0` with
`∑ δ_l log l ≤ δ` such that for each `ι` an `ι`-integral matrix, with determinant of valuation at
most `δ_l`, takes `y` to forms integral at `ι`. Suppose that `y` has covolume at most `c`: the Gram
determinant of every conjugate of the untwisted lift `D.Θ 1 y` is at most `exp c` in absolute value.
Then `c + 2 δ ≥ d (D.mainAmount - 3 f a log⁴ b)`. -/
theorem integral_forms_long (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  have hn' : (1 - D.completionFraction) * D.targetDim ≤ n :=
    (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (four_div_sq_lt_completionFraction D).le _) D.targetDim.cast_nonneg).trans hn
  have he : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4 := by positivity
  exact (mul_le_mul_of_nonneg_left (by linarith only [he]) D.targetDim.cast_nonneg).trans
    (integral_forms_long_of_completion_fraction hy hn' hδ hc)

end LowerBound

end New.Data
