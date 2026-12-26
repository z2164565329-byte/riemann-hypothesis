module

public import New.Reduction.PrimeSums
import New.Determinant.Twist.LongForms
import New.Reduction.ShortAndEnough

/-!
# The main inequality

One covolume, corrected by an index, is bounded from both sides. Write `dim` for the dimension of
the target (`targetDim`), `mainAmount` for the main amount and `rem` for the total remainder
(`totalRemainder`), weighted sums over primes less their expected values. Theorems A and B give a
family of `n ≤ dim` target forms, a bound `V` for the logarithm of the squared covolume of its lifts
(`TwistedLattice.CovolumeLe`) and a bound `δ` for its index (`TwistedLattice.IndexLe`). Up to
errors,

    mainAmount ≤ (V + 2 δ) / dim ≤ mainAmount - (n / dim) m rem,

where the lower bound is Theorem C. The main amount cancels.

Notions from other files:

* `Data P`: the data for the parameters `P` (a modulus `q₀` and a prime `d`). They bundle
  scales `x`, `x₁`, `b` in prescribed ranges (`D.logB = log b`), the number `D.m` of lifts, a set
  of places of the CM field `D.E`, the `b`-places, which carry the weight `b`, and primes for the
  levels. `D.a = x b`, and `D.f` is the number of infinite places of `D.E`.
* `D.normalizedPoincare g`: the translate `g 𝔭` by `g : D.chosenGL` of a fixed linear map `𝔭` from
  the source `D.ramifiedSourceForms` to the target `D.targetForms`.
* `D.integralRamified`: the source forms that are integral at every `ι : PrimePadicIso`.
* `D.errorUnit`: the unit of loss `f a log³ b`.

## The inputs

* Theorem A: (a) `span_short_integralRamified_eq_top_cubic` (size) and (b)
  `indexLe_normalizedPoincare_cutoff`
  (index), both in `New.Reduction.ShortAndEnough`.
* Theorem B: `enough_forms_at_selection_scale` in `New.Reduction.ShortAndEnough`.
* Theorem C: `integral_forms_long_at_selection_scale` in `New.Determinant.Twist.LongForms`,
  from a twist for each prime
  (`TwistedLattice.covolume_add_index_nonneg`) and the height of `Z(1) / Z(ξ_ι)`
  (`heightLe_chainDeterminant_one_div`).
* Hadamard's bound for the covolume: `TwistedLattice.covolumeLe_of_normSqAt_le`.
* The sign of the main amount: `mainAmount_nonneg`.

## What cancels, and where

* The main amount, between the upper and the lower bound: the comparison step of
  `cancel_main_amount`.
* The gains `∑ gain_l log l` in the size of the chain, against `log c_B`:
  `span_short_integralRamified_eq_top`.
* The constant `c₁ = (logDerivMean d 1 1).re`, between the period and the expected value
  `a (log (a / κ̄) + c₁)` of the prime sums:
  `TauCeti.OneSidedBound.jetSize_sub_mainPrimeSum_le`, used in the level estimate below.
* The excesses `a log (κ̄ M rd_E / 2π)` of the `m` lifts, against `a log N`, up to `O(a log b)`.
  Here `κ̄` is the geometric mean of the weights `κ` over the `f` places and `rd_E` is the root
  discriminant of `E`:
  `mul_jetSize_sub_mainPrimeSum_sub_le`.
* The main terms `log x`, `log x₁` and `c₁` of the prime sums, against their expected value:
  `totalRemainder_eq`.
* A constant that depends on `q₀`, between the two cut-offs: `sum_aPlaces_primeSum`.

## The errors per dimension

| source   | where             | amount                    |
|----------|-------------------|---------------------------|
| size     | Theorem A (a)     | `5 f a log³ b`              |
| index    | Theorems A (b), B | `62 f a log³ b (log x₁)²`  |
| covolume | Theorem C         | `11 f a log³ b`             |

The table includes both index charges. Greedy selection stops at a deficit
of `2 / (x^6 b)` or less. This still gives at least `63/64` of the dimension.
Since `16 ≤ (log x₁)²`, we obtain `m rem ≤ 64 f a log³ b (log x₁)²` in
`star_inequality_at_cutoffs`. Since `log⁶ x₁ ≤ log b`, this gives the exponent `10/3` in
`star_inequality_ten_thirds`.

## Relation to the literature

Earlier bounds for sums over primes by size against divisibility: Pritsker, The Gelfond–Schnirelman
method in prime number theory, 2005; Granville–Stark, ABC implies no Siegel zeros for L-functions of
characters with negative discriminant, 2000; Bombieri, Counting points on curves over finite fields,
Sém. Bourbaki 430, 1973; van Frankenhuijsen, The Riemann hypothesis for function fields over a
finite field, 2008.
-/

@[expose] public section

namespace New

open Real Finset Data Module Submodule

/-- Given a finite set `t` of translates whose normalized Poincaré images have dimension at least
`r` and satisfy `#t * dim(SourceForm) * D.cutoffLoss ≤ δ`, together with a spanning set `S` of
integral source forms whose translates all have squared norm at most `exp B` at every embedding,
there is a linearly independent family `y : Fin n → D.targetForms` of size `n ≥ r` whose lifts have
log-covolume at most `n * B` and index at most `δ`. -/
private lemma exists_independent_targetForms_bounds {P : Parameters} (D : Data P) {B δ r : ℝ}
    {t : Finset D.chosenGL} {S : Set D.ramifiedSourceForms}
    (hS_int : S ⊆ D.integralRamified)
    (hS_norm : ∀ φ ∈ S, ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp B)
    (hS_span : span ℂ S = ⊤)
    (h_translate_budget : #t * finrank ℂ D.SourceForm * D.cutoffLoss ≤ δ)
    (h_span_dimension : r ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range)) :
    ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧
      r ≤ n ∧
      D.targetLattice.CovolumeLe y (n * B) ∧
      D.targetLattice.IndexLe y δ := by
  -- A + B: take a basis from the images of short source forms under the chosen translates.
  obtain ⟨n, y, h_indep, h_near_full_rank, h_image_short⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ r ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' S := by
    let images : Set D.targetForms := ⋃ g ∈ t, D.normalizedPoincare g '' S
    have span_eq : span ℂ images = ⨆ g ∈ t, (D.normalizedPoincare g).range := by
      simp only [images, span_iUnion₂, span_image, hS_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  -- Covolume: each form has squared length at most `exp B`.
  have h_covolume_upper : D.targetLattice.CovolumeLe y (n * B) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g, -, φ, hφ, hφ_eq⟩ := h_image_short i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hS_norm φ hφ g σ
  -- Index: each translate in `t` contributes `cutoffLoss` per dimension of the full source.
  have h_index_upper : D.targetLattice.IndexLe y δ := by
    have hy_int (i : Fin n) : ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' D.integralRamified := by
      obtain ⟨g, hg, φ, hφ, hφ_eq⟩ := h_image_short i
      exact ⟨g, hg, φ, hS_int hφ, hφ_eq⟩
    exact (D.indexLe_normalizedPoincare_cutoff t hy_int).mono h_translate_budget
  exact ⟨n, y, h_indep, h_near_full_rank, h_covolume_upper, h_index_upper⟩

/-- The cost of the translates is at most `(51/20) log b` per target dimension.
Multiply by the loss at the two cutoffs before rounding the coefficient up to 31. -/
private lemma selection_index_le {P : Parameters} (D : Data P) {t : Finset D.chosenGL}
    (ht : #t * finrank ℂ D.SourceForm ≤ 51 / 20 * D.logB * D.targetDim) :
    #t * finrank ℂ D.SourceForm * D.cutoffLoss ≤
      D.targetDim * (31 * D.errorUnit * D.logX₁ ^ 2) := by
  have h_loss : 0 ≤ D.cutoffLoss := by unfold cutoffLoss; positivity
  calc
    _ ≤ 51 / 20 * D.logB * D.targetDim * D.cutoffLoss := by gcongr
    _ = D.targetDim * (153 / 5 * D.errorUnit * D.logX₁ ^ 2) := by
      unfold cutoffLoss errorUnit
      ring
    _ ≤ _ := by
      have hE : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
      gcongr
      norm_num

/-- Cancel the common main amount before dividing by the number of forms.
Only the nonnegative part of the upper bound can be enlarged from `n` to `d`.
This avoids any sign assumption on the remainder. -/
private lemma cancel_main_amount {P : Parameters} (D : Data P) {n : ℕ}
    (hn : (1 - 2 / (D.x ^ 6 * D.b)) * D.targetDim ≤ n) (hnd : n ≤ D.targetDim)
    (hc : D.targetDim * (D.mainAmount - 11 * D.errorUnit) ≤
      n * (D.mainAmount - D.m * D.totalRemainder + 5 * D.errorUnit) +
        2 * (D.targetDim * (31 * D.errorUnit * D.logX₁ ^ 2))) :
    D.m * D.totalRemainder ≤ 64 * D.errorUnit * D.logX₁ ^ 2 := by
  have hd : (0 : ℝ) < D.targetDim := by exact_mod_cast D.targetDim_pos
  have hE : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
  have hmin : 63 / 64 * D.targetDim ≤ (n : ℝ) := by
    have h : 2 / (D.x ^ 6 * D.b) ≤ 1 / 64 := D.le_of_hasLogBound
    exact (mul_le_mul_of_nonneg_right (by linarith only [h]) hd.le).trans hn
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hmin
  have hcancel := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ D.targetDim by exact_mod_cast hnd)
    (add_nonneg D.mainAmount_nonneg (by positivity : 0 ≤ 5 * D.errorUnit))
  -- The two index charges cost 62. The remaining 16 units cost at most one more.
  have hreserve : 16 * D.errorUnit ≤ D.errorUnit * D.logX₁ ^ 2 := by
    have hx : 4 ≤ D.logX₁ := by scale_arith D
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hE
  apply le_of_mul_le_mul_left _ hn_pos
  calc
    _ ≤ D.targetDim * (16 * D.errorUnit + 62 * D.errorUnit * D.logX₁ ^ 2) := by
      linear_combination hc + hcancel
    _ ≤ 63 / 64 * D.targetDim * (64 * D.errorUnit * D.logX₁ ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_left hreserve hd.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmin (by positivity)

/-- **Main inequality with both cutoff scales.** The loss per dimension is cubic
in `log b` times the square of `log x₁`. In particular, `log⁶ x₁ ≤ log b`
makes this a saving over a fourth power of `log b`. -/
theorem star_inequality_at_cutoffs {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ 64 * D.errorUnit * D.logX₁ ^ 2 := by
  obtain ⟨t, ht, hrank⟩ := D.enough_forms_at_selection_scale
  let B := D.mainAmount - D.m * D.totalRemainder + 5 * D.errorUnit
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp B}
  obtain ⟨n, y, hy, hn, hc, hδ⟩ :=
    exists_independent_targetForms_bounds D (B := B) (S := short)
      (fun _ h ↦ h.1) (fun _ h ↦ h.2) D.span_short_integralRamified_eq_top_cubic
      (selection_index_le D ht) hrank
  have hnd : n ≤ D.targetDim := by simpa using hy.fintype_card_le_finrank
  exact cancel_main_amount D hn hnd (integral_forms_long_at_selection_scale hy hn hδ hc)

/-- The separation of the logarithmic scales bounds the square of the
second cutoff logarithm by a cube root. -/
lemma Data.logX₁_sq_le_logB_third {P : Parameters} (D : Data P) :
    D.logX₁ ^ 2 ≤ D.logB ^ (1 / 3 : ℝ) := by
  have hx : 0 < D.logX₁ := Data.HasLogBound.pos D
  have hL : 0 < D.logB := Data.HasLogBound.pos D
  apply (Real.le_rpow_iff_log_le (by positivity) hL).mpr
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith only [D.log_logX₁_le_log_logB]

/-- **Main inequality in one scale.** The index contributes a cubic power of
`log b`. The harmonic estimate contributes at most another third of a power. -/
theorem star_inequality_ten_thirds {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * (64 * D.logB ^ (10 / 3 : ℝ)) := by
  have hL : 0 < D.logB := Data.HasLogBound.pos D
  have hE : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
  calc
    _ ≤ 64 * D.errorUnit * D.logX₁ ^ 2 := star_inequality_at_cutoffs D
    _ ≤ 64 * D.errorUnit * D.logB ^ (1 / 3 : ℝ) := by grw [D.logX₁_sq_le_logB_third]
    _ = _ := by
      rw [show (10 / 3 : ℝ) = (3 : ℕ) + 1 / 3 by norm_num, Real.rpow_add hL, Real.rpow_natCast]
      unfold errorUnit
      ring

/-- At every admissible scale the new factor is strictly below the fourth power. -/
lemma Data.ten_thirds_lt_logB_four {P : Parameters} (D : Data P) :
    64 * D.logB ^ (10 / 3 : ℝ) < D.logB ^ 4 := by
  have hL : 0 < D.logB := HasLogBound.pos D
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num)
    (by positivity), Real.log_rpow hL, Real.log_pow, Nat.cast_ofNat]
  have h64 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64)
  scale_arith D

/-- **Main inequality.** The original fifth-power estimate follows at once. -/
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  refine (star_inequality_ten_thirds D).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact D.ten_thirds_lt_logB_four.le.trans D.le_of_hasLogBound

end New
