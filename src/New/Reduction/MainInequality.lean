module

import Mathlib.Data.Rat.Cast.OfScientific
import New.Reduction.CovolumeComparison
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
* `D.errorUnit`: the unit of loss `exp(20) f a log b`.

## The inputs

* Theorem A: (a) `span_short_integralRamified_eq_top` (size) and (b) `indexLe_normalizedPoincare`
  and `indexLe_tail` (index), all in `New.Reduction.ShortAndEnough`.
* Theorem B: `exists_le_finrank_at_scale` in `New.Reduction.ShortAndEnough`.
* Theorem C: `integral_forms_long` in `New.Determinant.Twist.LongForms`, from a twist for each prime
  (`TwistedLattice.covolume_add_index_nonneg`) and the height of `Z(1) / Z(ξ_ι)`
  (`heightLe_chainDeterminant_one_div`).
* Hadamard's bound for the covolume: `TwistedLattice.covolumeLe_of_normSqAt_le`.
* The sign of the main amount: `mainAmount_nonneg`.

## What cancels, and where

* The main amount, between the upper and the lower bound: the comparison step of
  `star_inequality`.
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

Put `u = exp(20) f a log b`. The first selection costs at most `6 log x` source
dimensions per target dimension. Its index contribution is at most
`204 f a log x log x₁`, less than a quarter unit of `f a log b`.
For the second selection the level costs at most `(33/4) f a log b`.
Only the extra vectors count away from the level. Their fraction is at most
`1 / x²`, so their contribution is at most `(1/2) f a log b`.

The index therefore costs at most `9 f a log b` per target dimension.
Theorem A (a) costs `3 u` and Theorem C costs `5 u`. The final inequality is
`m rem ≤ 9 u`.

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

/-- Extend an independent family using elements of `S`. We require only the
dimension of `span S`, so `S` need not span the whole space. -/
private lemma exists_extension_from_set {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {n : ℕ} {y : Fin n → V}
    (hy : LinearIndependent K y) (S : Set V) :
    ∃ (k : ℕ) (z : Fin k → V), (∀ i, z i ∈ S) ∧
      LinearIndependent K (Sum.elim y z) ∧ finrank K (span K S) ≤ n + k := by
  let Y : Submodule K V := span K (Set.range y)
  obtain ⟨w, hw, hsp, hw'⟩ := exists_fun_fin_finrank_span_eq K (Y.mkQ '' S)
  choose z hz hzw using fun i ↦ (Set.mem_image _ _ _).mp (hw i)
  have hz' : LinearIndependent K (Y.mkQ ∘ z) := by rwa [← funext hzw] at hw'
  have hi := (linearIndependent_span hy).sumElim_of_quotient z hz'
  refine ⟨_, z, hz, hi, ?_⟩
  have hmap : (span K S).map Y.mkQ = (span K (Set.range z)).map Y.mkQ := by
    have hzw' : Y.mkQ ∘ z = w := funext hzw
    rw [← span_image, ← span_image, ← Set.range_comp, hzw', hsp]
  have hsub : span K S ≤ span K (Set.range (Sum.elim y z)) := by
    rw [Set.Sum.elim_range, span_union]
    have h := map_le_iff_le_comap.mp hmap.le
    rwa [comap_map_mkQ] at h
  simpa only [finrank_span_eq_card hi, Fintype.card_sum, Fintype.card_fin] using finrank_mono hsub

section Selection

variable {P : Parameters} (D : Data P)

/-- The first selection fixes the cost of most vectors. The second determines
the final rank, but only the remaining codimension can contribute new vectors. -/
private lemma exists_two_families (S : Set D.ramifiedSourceForms) (hS : span ℂ S = ⊤)
    (t v : Finset D.chosenGL)
    (ht : (1 - 1 / D.x ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range))
    (hv : (1 - 1 / D.b ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ g ∈ v, (D.normalizedPoincare g).range)) :
    ∃ (n k : ℕ) (y : Fin n → D.targetForms) (z : Fin k → D.targetForms),
      (∀ i, ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' S) ∧
      (∀ i, ∃ g ∈ v, z i ∈ D.normalizedPoincare g '' S) ∧
      LinearIndependent ℂ (Sum.elim y z) ∧
      (1 - 1 / D.b ^ 2) * D.targetDim ≤ ((n + k : ℕ) : ℝ) ∧
      (k : ℝ) ≤ 1 / D.x ^ 2 * D.targetDim := by
  let images (u : Finset D.chosenGL) : Set D.targetForms := ⋃ g ∈ u, D.normalizedPoincare g '' S
  have hspan (u : Finset D.chosenGL) :
      span ℂ (images u) = ⨆ g ∈ u, (D.normalizedPoincare g).range := by
    simp only [images, span_iUnion₂, span_image, hS, Submodule.map_top]
  rw [← hspan t] at ht
  rw [← hspan v] at hv
  obtain ⟨y, hy, -, hind⟩ := exists_fun_fin_finrank_span_eq ℂ (images t)
  obtain ⟨k, z, hz, hi, hr⟩ := exists_extension_from_set hind (images v)
  refine ⟨_, k, y, z, fun i ↦ ?_, fun i ↦ ?_, hi, hv.trans (by exact_mod_cast hr), ?_⟩
  · simpa only [images, Set.mem_iUnion, exists_prop] using hy i
  · simpa only [images, Set.mem_iUnion, exists_prop] using hz i
  have hdim : (finrank ℂ (span ℂ (images t)) : ℝ) + k ≤ D.targetDim := by
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] using
      (Nat.cast_le (α := ℝ)).mpr hi.fintype_card_le_finrank
  linarith

/-- Combined index bound using the full colength bound first and the
per-vector collision cost on the extension. -/
private lemma two_families_index {t v : Finset D.chosenGL} {n k : ℕ}
    {y : Fin n → D.targetForms} {z : Fin k → D.targetForms}
    (hy : ∀ i, ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' D.integralRamified)
    (hz : ∀ i, ∃ g ∈ v, z i ∈ D.normalizedPoincare g '' D.integralRamified)
    (ht : #t * finrank ℂ D.ramifiedSourceForms ≤ 2 * D.targetDim * log (2 * D.x ^ 2))
    (hv : #v * finrank ℂ D.ramifiedSourceForms ≤ 2 * D.targetDim * log (2 * D.b ^ 2))
    (hk : (k : ℝ) ≤ 1 / D.x ^ 2 * D.targetDim) :
    D.targetLattice.IndexLe (Sum.elim y z) (D.targetDim * (D.errorUnit / 4)) := by
  refine ((D.indexLe_normalizedPoincare t hy).sumElim (D.indexLe_tail v hz)).mono ?_
  have hX : 0 < D.logX₁ := HasLogBound.pos D
  have hL : 0 < D.logB := HasLogBound.pos D
  have h₁ : 1000 * (D.logX * D.logX₁) ≤ D.logB := by
    calc
      _ = (1000 * D.logX) * D.logX₁ := by ring
      _ ≤ D.logX₁ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right D.logX_le_logX₁ hX.le
      _ ≤ _ := D.le_of_hasLogBound
  have h₂ : 34 * D.m * D.logX₁ ≤ D.x ^ 2 * D.logB := D.le_of_hasLogBound
  have h := CovolumeComparison.index_le_of_two_selections (A := D.f * (D.a : ℝ))
    (by exact D.le_of_hasLogBound) (HasLogBound.pos D : 0 < D.b)
    (by rw [show log D.b = D.logB from log_exp _]; exact D.le_of_hasLogBound)
    (Nat.cast_nonneg _) (by positivity) hX.le (Nat.cast_nonneg _) ht hv hk
    (by rwa [show log D.x = D.logX from log_exp _, show log D.b = D.logB from log_exp _])
    (by rwa [show log D.b = D.logB from log_exp _])
  rw [show log D.b = D.logB from log_exp _] at h
  have he : (36 : ℝ) ≤ exp 20 := by
    rw [show (20 : ℝ) = 10 + 10 by norm_num, exp_add]
    nlinarith [add_one_le_exp 10]
  unfold Data.errorUnit
  linarith only [h, mul_le_mul_of_nonneg_right he
    (by positivity : (0 : ℝ) ≤ D.targetDim * (D.f : ℝ) * D.a * D.logB)]

end Selection

/-- **Main inequality with one logarithm.** The first selection controls the
cost on most of the target, and the second ensures a near-full-rank family. -/
theorem star_inequality_linear {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ 9 * D.errorUnit := by
  obtain ⟨t, ht, hdim⟩ := D.exists_le_finrank_at_scale (c := D.x)
    D.le_of_hasLogBound D.le_of_hasLogBound
  obtain ⟨hd, v, hv, hdim'⟩ := D.enough_forms
  let B := D.mainAmount - D.m * D.totalRemainder + 3 * D.errorUnit
  let S : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp B}
  obtain ⟨n, k, y, z, hy, hz, hi, hr, hk⟩ :=
    exists_two_families D S D.span_short_integralRamified_eq_top t v hdim hdim'
  let e : Fin n ⊕ Fin k ≃ Fin (n + k) := finSumFinEquiv
  let u := Sum.elim y z ∘ e.symm
  have hu : LinearIndependent ℂ u := hi.comp _ e.symm.injective
  have hsize {w : D.targetForms} {s : Finset D.chosenGL}
      (hw : ∃ g ∈ s, w ∈ D.normalizedPoincare g '' S) (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt w σ ≤ exp B := by
    obtain ⟨g, -, φ, hφ, rfl⟩ := hw
    rw [normSqAt_targetLattice]
    exact hφ.2 g σ
  have hc : D.targetLattice.CovolumeLe u (((n + k : ℕ) : ℝ) * B) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    simp only [u, Function.comp_apply]
    cases e.symm i with
    | inl j => exact hsize (hy j) σ
    | inr j => exact hsize (hz j) σ
  have hint {w : D.targetForms} {s : Finset D.chosenGL}
      (hw : ∃ g ∈ s, w ∈ D.normalizedPoincare g '' S) :
      ∃ g ∈ s, w ∈ D.normalizedPoincare g '' D.integralRamified := by
    obtain ⟨g, hg, φ, hφ, rfl⟩ := hw
    exact ⟨g, hg, φ, hφ.1, rfl⟩
  have hidx : D.targetLattice.IndexLe u (D.targetDim * (D.errorUnit / 4)) := by
    refine .of_comp_equiv e ?_
    rw [show u ∘ e = Sum.elim y z by ext i; simp [u]]
    refine two_families_index D (fun i ↦ hint (hy i)) (fun i ↦ hint (hz i)) ?_ ?_ hk
    · refine le_trans ?_ ht
      gcongr
      exact D.ramifiedSourceForms.finrank_le
    · refine le_trans ?_ hv
      gcongr
      exact D.ramifiedSourceForms.finrank_le
  -- The determinant estimate accepts four times the rank loss of our second selection.
  have hr' : (1 - 4 / D.b ^ 2) * D.targetDim ≤ ((n + k : ℕ) : ℝ) := by
    refine le_trans ?_ hr
    gcongr
    norm_num
  have hlow := integral_forms_long hu hr' hidx hc
  have hn : n + k ≤ D.targetDim := by simpa using hu.fintype_card_le_finrank
  have he : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
  exact CovolumeComparison.weightedRemainder_le_nine_mul
    D.le_of_hasLogBound hd hn hr he (add_nonneg D.mainAmount_nonneg
      (mul_nonneg (by norm_num) he)) le_rfl le_rfl hlow

/-- A quantitative comparison on the entire admissible range. This compares the
two upper bounds, without a sign hypothesis on the remainder. -/
theorem star_linear_bound_comparison {P : Parameters} (D : Data P) :
    (10 : ℝ) ^ 10000 * (9 * D.errorUnit) < D.f * D.a * D.logB ^ 5 := by
  have h₂ : (10 : ℝ) ^ 2 ≤ exp 5 := by
    calc
      _ ≤ (1 / 8 + 1 : ℝ) ^ 40 := by norm_num
      _ ≤ exp (1 / 8) ^ 40 := pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
      _ = exp 5 := by rw [← exp_natCast_mul]; norm_num
  have h : (10 : ℝ) ^ 10000 ≤ exp 25000 := by
    calc
      _ = ((10 : ℝ) ^ 2) ^ 5000 := by rw [← pow_mul]
      _ ≤ exp 5 ^ 5000 := pow_le_pow_left₀ (by norm_num) h₂ _
      _ = exp 25000 := by rw [← exp_natCast_mul]; norm_num
  have hl : exp 25000 * (9 * exp 20 * D.logB) < D.logB ^ 5 := D.lt_of_hasLogBound
  have hf : (0 : ℝ) < D.f := HasLogBound.pos D
  have ha : (0 : ℝ) < D.a := HasLogBound.pos D
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h
    (mul_nonneg (by norm_num) (HasLogBound.pos D).le)) ?_
  unfold Data.errorUnit
  calc
    _ = D.f * D.a * (exp 25000 * (9 * exp 20 * D.logB)) := by ring
    _ < _ := mul_lt_mul_of_pos_left hl (mul_pos hf ha)

/-- **Main inequality.** For the data `D` we have `m rem ≤ f a log⁵ b`.

The parameters `P` are a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. The scales are
integers with `(log b) ^ 100 ≤ x`, `x ^ 1000 ≤ x₁`, `x₁ ^ 100 ≤ b` and
`log log b ≥ 100 P.constantBound`. -/
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  refine (star_inequality_linear D).trans ?_
  calc
    _ ≤ 2 ^ 14 * D.errorUnit :=
      mul_le_mul_of_nonneg_right (by norm_num) (HasLogBound.pos D).le
    _ ≤ _ := D.le_of_hasLogBound

end New
