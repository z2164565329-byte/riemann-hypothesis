module

public import Lib.CyclotomicZeta.Continuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Entire factors between cyclotomic levels

An inclusion of levels gives a relative zeta function. With two sublevels one can
also remove both inherited character families, restoring their intersection exactly
once. All formulas are multiplicative identities. In particular they do not divide
by a zeta value at a possible common zero.
-/

@[expose] public section

noncomputable section

open DirichletCharacter Finset

namespace CyclotomicZeta

variable {n a b : ℕ} [NeZero n]

/-- The characters at level `n` coming from level `a` are exactly those whose conductor
divides `a`. The characterization also works when the two levels have different conductors. -/
private theorem in_range_iff (ha : a ∣ n) (χ : DirichletCharacter ℂ n) :
    χ ∈ Set.range (changeLevel ha) ↔ χ.conductor ∣ a := by
  rw [← χ.mem_conductorSet_iff_conductor_dvd ha]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨ha, ψ, rfl⟩
  · rintro ⟨_, ψ, hψ⟩
    exact ⟨ψ, hψ.symm⟩

/-- The product over inherited characters is the whole zeta product at the lower level.
At a prime dividing the higher level, this uses the primitive representatives. -/
theorem prod_inherited [NeZero a] (ha : a ∣ n) (s : ℂ) :
    (∏ χ : DirichletCharacter ℂ n with χ.conductor ∣ a, χ.primitiveCharacter.LFunction s) =
      zeta a s := by
  rw [prod_filter]
  symm
  refine Fintype.prod_of_injective (changeLevel ha) (changeLevel_injective ha) _ _ ?_ ?_
  · intro χ hχ
    exact ite_eq_right (mt (in_range_iff ha χ).mpr hχ)
  · intro ψ
    rw [ite_eq_left ((in_range_iff ha _).mp ⟨ψ, rfl⟩), LFunction_primitiveCharacter_changeLevel]

/-- The primitive factors from the ambient level which neither sublevel supplies.
For `a = b` this is the relative factor for a single lower level. -/
def extra (n a b : ℕ) [NeZero n] (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ n with ¬ χ.conductor ∣ a ∧ ¬ χ.conductor ∣ b,
    χ.primitiveCharacter.LFunction s

/-- The principal character has conductor one, hence never contributes to this factor. -/
theorem primitive_ne_one {χ : DirichletCharacter ℂ n} (ha : ¬ χ.conductor ∣ a) :
    χ.primitiveCharacter ≠ 1 := by
  intro h
  rw [χ.primitiveCharacter_eq_one_iff.mp h, conductor_one] at ha
  exact ha (one_dvd _)

/-- The relative factor is entire, including at the pole of the two zeta functions. -/
theorem differentiable_extra (n a b : ℕ) [NeZero n] : Differentiable ℂ (extra n a b) :=
  Differentiable.fun_finsetProd fun _ hχ ↦
    differentiable_LFunction (primitive_ne_one (mem_filter.mp hχ).2.1)

/-- Unconditional nonvanishing on the closed half-plane of real part at least one. -/
theorem extra_ne_zero_of_one_le_re (n a b : ℕ) [NeZero n] {s : ℂ} (hs : 1 ≤ s.re) :
    extra n a b s ≠ 0 :=
  prod_ne_zero_iff.mpr fun χ hχ ↦ χ.primitiveCharacter.LFunction_ne_zero_of_one_le_re
    (.inl (primitive_ne_one (mem_filter.mp hχ).2.1)) hs

/-- Factorization in a tower, with no division at common zeros. -/
theorem zeta_relative [NeZero a] (ha : a ∣ n) (s : ℂ) :
    zeta n s = zeta a s * extra n a a s := by
  rw [← prod_inherited ha, extra]
  simp only [and_self]
  exact (prod_filter_mul_prod_filter_not _ _ _).symm

scoped instance gcdNeZero (a b : ℕ) [NeZero a] : NeZero (a.gcd b) :=
  ⟨(Nat.gcd_pos_of_pos_left b (NeZero.pos a)).ne'⟩

/-- Inclusion-exclusion for two sublevels of any common multiple `n`. A character occurs in
both families exactly when its conductor divides the greatest common divisor. -/
theorem zeta_pair [NeZero a] [NeZero b] (ha : a ∣ n) (hb : b ∣ n) (s : ℂ) :
    zeta n s * zeta (a.gcd b) s = zeta a s * zeta b s * extra n a b s := by
  rw [← prod_inherited ((Nat.gcd_dvd_left a b).trans ha), ← prod_inherited ha,
    ← prod_inherited hb, extra, zeta]
  simp only [prod_filter, Nat.dvd_gcd_iff, ← prod_mul_distrib]
  refine prod_congr rfl fun χ _ ↦ ?_
  by_cases ha' : χ.conductor ∣ a <;> by_cases hb' : χ.conductor ∣ b <;> simp [ha', hb']

/-- Count all lifts from a single sublevel. Injectivity is important here since a lift
preserves the primitive character even when several primes divide both levels. -/
private theorem card_inherited [NeZero a] (ha : a ∣ n) :
    #{χ : DirichletCharacter ℂ n | χ.conductor ∣ a} = a.totient := by
  classical
  have h : univ.filter (fun χ : DirichletCharacter ℂ n ↦ χ.conductor ∣ a) =
      univ.image (changeLevel (R := ℂ) ha) := by
    ext χ
    simp [← in_range_iff ha, Set.mem_range]
  rw [h, card_image_of_injective _ (changeLevel_injective ha), card_univ,
    ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]

/-- The exact number of primitive factors in the remaining product, written additively
to avoid truncated subtraction. -/
theorem card_extra [NeZero a] [NeZero b] (ha : a ∣ n) (hb : b ∣ n) :
    a.totient + b.totient +
      #{χ : DirichletCharacter ℂ n | ¬ χ.conductor ∣ a ∧ ¬ χ.conductor ∣ b} =
      n.totient + (a.gcd b).totient := by
  have hn : n.totient = ∑ _χ : DirichletCharacter ℂ n, (1 : ℕ) := by
    simp [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [← card_inherited ha, ← card_inherited hb, hn,
    ← card_inherited ((Nat.gcd_dvd_left a b).trans ha)]
  simp only [card_filter, Nat.dvd_gcd_iff, ← sum_add_distrib]
  refine sum_congr rfl fun χ _ ↦ ?_
  by_cases ha' : χ.conductor ∣ a <;> by_cases hb' : χ.conductor ∣ b <;> simp [ha', hb']

end CyclotomicZeta
