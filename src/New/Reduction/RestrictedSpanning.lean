/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Spreading
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Choosing the restricted images directly

The pinned Tau Ceti version has the range estimate. The argument here chooses
maps on the restricted subspace, with the rank lost on restriction incorporated
in the recurrence. Count each selected map at the dimension of its full source.

The source of this argument is our Tau Ceti contribution
<https://github.com/TauCetiProject/TauCeti/pull/73260>.
-/

public section

open Module Finset Submodule LinearMap

namespace TauCeti

section

variable {K V W Θ : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {B : Θ → V →ₗ[K] W}

/-- At the zero subspace, the spreading condition forces some map to have rank at least
`(1/2 - η) dim V`. Hence that many dimensions must fit in the target. -/
theorem IsSpread.mul_finrank_le {η : ℝ} (hB : IsSpread B η) (hW : 0 < finrank K W) :
    (1 / 2 - η) * finrank K V ≤ (finrank K W : ℝ) := by
  have : FiniteDimensional K W := .of_finrank_pos hW
  rcases (finrank K V).eq_zero_or_pos with hv | hv
  · simp [hv]
  have : FiniteDimensional K V := .of_finrank_pos hv
  obtain ⟨s, hs⟩ := isSpread_iff.mp hB ⊥
  rw [finrank_bot, Nat.cast_zero, zero_div, add_zero, comap_bot] at hs
  have he : (finrank K (range (B s)) : ℝ) + finrank K (ker (B s)) = finrank K V := by
    exact_mod_cast (B s).finrank_range_add_finrank_ker
  have hi : (finrank K (range (B s)) : ℝ) ≤ finrank K W := by
    exact_mod_cast Submodule.finrank_le _
  linarith

/-- One restricted image adds at least the dimension predicted by spreading, less the
codimension of the restriction. Subtracting the limiting deficit `2 (η + δ) dim W`
leaves a multiplicative recurrence. -/
private theorem IsSpread.exists_codim_sup_map_le [FiniteDimensional K V] [FiniteDimensional K W]
    {η δ : ℝ} (hB : IsSpread B η) (hW : 0 < finrank K W)
    (U : Submodule K V) (hU : (finrank K V : ℝ) - finrank K U ≤ δ * finrank K V)
    (F : Submodule K W) :
    ∃ s, (finrank K W : ℝ) - finrank K ↥(F ⊔ U.map (B s)) - 2 * (η + δ) * finrank K W ≤
      (1 - finrank K V / (2 * finrank K W)) *
        (finrank K W - finrank K F - 2 * (η + δ) * finrank K W) := by
  obtain ⟨s, hs⟩ := isSpread_iff.mp hB F
  refine ⟨s, ?_⟩
  let A := (B s).comp U.subtype
  have hpre : finrank K (F.comap A) ≤ finrank K (F.comap (B s)) := by
    rw [show F.comap A = (F.comap (B s)).comap U.subtype from rfl, finrank_comap_subtype]
    exact finrank_mono inf_le_left
  have hdim : finrank K F + finrank K U ≤
      finrank K ↥(F ⊔ U.map (B s)) + finrank K (F.comap (B s)) := by
    have he : range A = U.map (B s) := by
      unfold A
      rw [range_comp, U.range_subtype]
    rw [← he, ← A.finrank_sup_range_add_finrank_comap F]
    exact Nat.add_le_add_left hpre _
  have hdim' : (finrank K F : ℝ) + finrank K U ≤
      finrank K ↥(F ⊔ U.map (B s)) + (finrank K (F.comap (B s)) : ℝ) := by
    exact_mod_cast hdim
  have ident : (finrank K V : ℝ) / (2 * finrank K W) *
      (finrank K W - finrank K F - 2 * (η + δ) * finrank K W) =
      (1 - ((1 + finrank K F / finrank K W) / 2 + η) - δ) * finrank K V := by
    field_simp
    ring
  rw [sub_mul, one_mul, ident]
  linarith only [hdim', hs, hU]

/-- After at most `l` choices the missing dimension above the threshold
`2 (η + δ) dim W` decays geometrically. Here `η` is the spreading error and `δ` bounds
the missing share of the source. Selecting the images of `U` directly avoids a loss
proportional to the number of maps. -/
theorem IsSpread.exists_card_le_and_codim_biSup_map_le {η δ : ℝ} (hB : IsSpread B η)
    (U : Submodule K V) (hU : (finrank K V : ℝ) - finrank K U ≤ δ * finrank K V) (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ l ∧
      (finrank K W : ℝ) - finrank K ↥(⨆ s ∈ t, U.map (B s)) - 2 * (η + δ) * finrank K W ≤
        max 0 (1 - (finrank K V : ℝ) / (2 * finrank K W)) ^ l *
          (finrank K W - 2 * (η + δ) * finrank K W) := by
  classical
  rcases (finrank K W).eq_zero_or_pos with hw | hw
  · exact ⟨∅, by simp, by simp [hw]⟩
  rcases (finrank K V).eq_zero_or_pos with hv | hv
  · exact ⟨∅, by simp, by simp [hv]⟩
  have := Module.finite_of_finrank_pos hw
  have := Module.finite_of_finrank_pos hv
  let r := (finrank K V : ℝ) / (2 * finrank K W)
  let q := max 0 (1 - r)
  let d := 2 * (η + δ) * finrank K W
  let D (t : Finset Θ) : ℝ := finrank K W - finrank K ↥(⨆ s ∈ t, U.map (B s)) - d
  have hq : 0 ≤ q := le_max_left _ _
  change ∃ t : Finset Θ, #t ≤ l ∧ D t ≤ q ^ l * (finrank K W - d)
  induction l with
  | zero => exact ⟨∅, le_rfl, by simp [D]⟩
  | succ l ih =>
    obtain ⟨t, ht, hd⟩ := ih
    have hnext : q * D t ≤ q ^ (l + 1) * (finrank K W - d) := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hd hq
    rcases le_total (D t) 0 with h | h
    · refine ⟨t, ht.trans l.le_succ, le_trans ?_ hnext⟩
      have hq₁ : q ≤ 1 := max_le zero_le_one (sub_le_self _ (by unfold r; positivity))
      simpa using mul_le_mul_of_nonpos_right hq₁ h
    obtain ⟨s, hs⟩ := hB.exists_codim_sup_map_le hw U hU (⨆ i ∈ t, U.map (B i))
    refine ⟨insert s t, (card_insert_le s t).trans (by omega), le_trans ?_ hnext⟩
    have he : D (insert s t) ≤ (1 - r) * D t := by
      unfold D
      rwa [Finset.iSup_insert, sup_comm]
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h)

-- The quadratic improvement over 1 - r ≤ exp (-r) pays for rounding down one step.
private theorem pow_floor_div_le_exp_neg {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L)
    (hL : 2 ≤ L) : max 0 (1 - r) ^ ⌊L / r⌋₊ ≤ Real.exp (-L) := by
  obtain h | h := le_or_gt 1 r
  · have hl : 0 < ⌊L / r⌋₊ := Nat.floor_pos.mpr ((one_le_div hr).mpr hrL)
    rw [max_eq_left (sub_nonpos.mpr h), zero_pow hl.ne']
    exact (Real.exp_pos _).le
  have h₁ := sub_pos.mpr h
  rw [max_eq_right h₁.le, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have hlog : 2 * r / (2 - r) ≤ -Real.log (1 - r) := by
    rw [← Real.log_inv]
    have he : (1 - r)⁻¹ = 1 + r / (1 - r) := by field_simp; ring
    rw [he]
    refine le_trans (le_of_eq ?_) (Real.le_log_one_add_of_nonneg (by positivity))
    have hh : 0 < 2 - r := by linarith
    field_simp
    ring
  have hf : L < (⌊L / r⌋₊ + 1 : ℝ) * r :=
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hb : L ≤ (⌊L / r⌋₊ : ℝ) * (2 * r / (2 - r)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 2 - r)]
    nlinarith
  linarith only [hb.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))]

/-- **Logarithmic budget for restricted images.** At cost `2 L dim W` one can miss at
most a share `2 (η + δ) + exp (-L)` of the target. The cost counts every selected map
at the dimension of the full source. If a nonzero span is required, the budget must
cover at least one map, as in `hbudget`. -/
theorem IsSpread.exists_card_mul_finrank_le_and_codim_biSup_map_le {η δ L : ℝ}
    (hB : IsSpread B η) (hV : 0 < finrank K V) (U : Submodule K V)
    (hU : (finrank K V : ℝ) - finrank K U ≤ δ * finrank K V)
    (hL : 2 ≤ L) (hbudget : (finrank K V : ℝ) ≤ 2 * L * finrank K W) :
    ∃ t : Finset Θ, #t * finrank K V ≤ 2 * L * finrank K W ∧
      (finrank K W : ℝ) - finrank K ↥(⨆ s ∈ t, U.map (B s)) ≤
        (2 * (η + δ) + Real.exp (-L)) * finrank K W := by
  have hv : (0 : ℝ) < finrank K V := by exact_mod_cast hV
  have hw : (0 : ℝ) < finrank K W := by
    refine (Nat.cast_nonneg _).lt_of_ne fun h ↦ ?_
    rw [← h, mul_zero] at hbudget
    exact hv.not_ge hbudget
  have : FiniteDimensional K V := .of_finrank_pos hV
  have hd : 0 ≤ η + δ := by
    obtain ⟨s, hs⟩ := isSpread_iff.mp hB ⊤
    rw [comap_top, finrank_top, finrank_top, div_self hw.ne'] at hs
    have hu : (finrank K U : ℝ) ≤ finrank K V := by exact_mod_cast U.finrank_le
    apply nonneg_of_mul_nonneg_left _ hv
    linarith
  set r := (finrank K V : ℝ) / (2 * finrank K W) with hr
  have hr₀ : 0 < r := by positivity
  have hrL : r ≤ L := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨t, ht, h⟩ := hB.exists_card_le_and_codim_biSup_map_le U hU ⌊L / r⌋₊
  refine ⟨t, ?_, ?_⟩
  · have htr : (#t : ℝ) * r ≤ L :=
      (le_div_iff₀ hr₀).mp ((Nat.cast_le.mpr ht).trans
        (Nat.floor_le (div_nonneg (by linarith) hr₀.le)))
    rw [hr, ← mul_div_assoc, div_le_iff₀ (by positivity)] at htr
    linarith
  · have he := pow_floor_div_le_exp_neg hr₀ hrL hL
    have hs : (finrank K W : ℝ) - 2 * (η + δ) * finrank K W ≤ finrank K W :=
      sub_le_self _ (by positivity)
    have hfinal := h.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    linarith only [hfinal, mul_le_mul_of_nonneg_right he hw.le]

end

private theorem two_le_log_two_mul_sq {b : ℝ} (hb : 4 ≤ b ^ 2) :
    2 ≤ Real.log (2 * b ^ 2) := by
  have h := Real.le_log_one_add_of_nonneg (x := 1) zero_le_one
  norm_num at h
  calc
    _ ≤ Real.log ((2 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num; linarith
    _ ≤ _ := Real.log_le_log (by norm_num) (by linarith)

/-- **Few translates on a large source subspace.** For `b² ≥ 4`, the images of a subspace
of codimension at most `dim V / (16 b²)` can span all but `dim W / b²` dimensions at a
total cost of at most `2 log(2 b²) dim W`, counting each map at full source dimension. -/
theorem IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_map_of_four_le_sq
    {K V W Θ : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {B : Θ → V →ₗ[K] W} {b : ℝ}
    (hB : IsSpread B (3 / (16 * b ^ 2))) (hb : 4 ≤ b ^ 2) (hV : 0 < finrank K V)
    (U : Submodule K V) (hU : (finrank K V : ℝ) - finrank K U ≤
      (16 * b ^ 2)⁻¹ * finrank K V) :
    ∃ t : Finset Θ, #t * finrank K V ≤ 2 * Real.log (2 * b ^ 2) * finrank K W ∧
      (1 - 1 / b ^ 2) * finrank K W ≤ finrank K ↥(⨆ s ∈ t, U.map (B s)) := by
  rcases (finrank K W).eq_zero_or_pos with hw | hw
  · exact ⟨∅, by simp [hw], by simp [hw]⟩
  have hb₂ : 0 < b ^ 2 := by linarith
  have hL := two_le_log_two_mul_sq hb
  have hη : 3 / (16 * b ^ 2) ≤ 1 / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hcost : (finrank K V : ℝ) ≤ 2 * Real.log (2 * b ^ 2) * finrank K W := by
    have hdim := hB.mul_finrank_le hw
    have hv := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (finrank K V))
    have hl := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (finrank K W))
    linarith only [hdim, hv, hl]
  obtain ⟨t, ht, hr⟩ :=
    hB.exists_card_mul_finrank_le_and_codim_biSup_map_le hV U hU hL hcost
  refine ⟨t, ht, ?_⟩
  have he : 2 * (3 / (16 * b ^ 2) + (16 * b ^ 2)⁻¹) +
      Real.exp (-Real.log (2 * b ^ 2)) = 1 / b ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (mul_pos (by norm_num) hb₂)]
    field_simp
    ring
  rw [he] at hr
  linarith only [hr]

end TauCeti
