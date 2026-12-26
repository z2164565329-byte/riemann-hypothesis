/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.DirichletCharacter.ArithmeticFunction
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Subfield
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BellSeries
import TauCeti.NumberTheory.DirichletCharacter.BellSeries
import New.AbelianEulerFactor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.LSeries.Convolution
import New.AbelianSplitting
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# The Dedekind zeta function of a cyclotomic subfield

Pull each character of the subfield's Galois group back along the Artin map and take the
primitive Dirichlet character it induces. The product of the resulting L-functions is the
Dedekind zeta function of the subfield in the half-plane of absolute convergence.

The local comparison takes place in the polynomial ring. The order of Frobenius modulo
inertia gives the degree of each prime above `p`, and its index gives the number of primes.
Passing to reciprocal Bell series gives equality of the Dirichlet coefficients, including
at powers of primes dividing the level. The convolution argument follows the full-field
calculation in `TauCeti.NumberTheory.NumberField.Cyclotomic.DedekindZeta`.
-/

public section

open Ideal IsDedekindDomain NumberField DirichletCharacter
open TauCeti TauCeti.IdealArithmeticFunction
open scoped IsMulCommutative NumberField

namespace IntermediateField

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] (E : IntermediateField ℚ L)

private theorem prod_one_sub_X_pow_of_order {G A : Type*} [Group G] [IsMulCommutative G] [Finite G]
    (f : (ZMod N)ˣ →* G) {p : ℕ} (hp : p.Prime) {g : G} (hg : g ∈ f.frobeniusCoset hp 1)
    (t : Finset A) (r : A → ℕ)
    (hr : ∀ x ∈ t, r x = orderOf (QuotientGroup.mk' (f.cyclotomicInertia p) g))
    (hc : t.card * orderOf (QuotientGroup.mk' (f.cyclotomicInertia p) g) =
      Nat.card (G ⧸ f.cyclotomicInertia p)) :
    ∏ x ∈ t, (1 - Polynomial.X ^ r x : Polynomial ℂ) =
      ∏ χ : G →* ℂˣ, (1 - Polynomial.C
        ((primitiveCharacter (MulChar.ofUnitHom (χ.comp f))) p) * Polynomial.X) := by
  have : NeZero (Monoid.exponent (G ⧸ f.cyclotomicInertia p)) :=
    ⟨Monoid.exponent_ne_zero_of_finite (G := G ⧸ f.cyclotomicInertia p)⟩
  rw [f.prod_one_sub_C_primitiveCharacter_comp_prime_mul_X hp hg,
    ← hc, Nat.mul_div_cancel _ (orderOf_pos _), ← Finset.prod_const]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [hr x hx]

/-- Local Euler-factor identity for a cyclotomic subfield, including ramified primes. -/
theorem prod_one_sub_X_pow_inertiaDeg_eq_prod_cyclotomicArtin {p : ℕ} (hp : p.Prime) :
    ∏ P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 E),
        (1 - Polynomial.X ^ P.inertiaDeg ℤ : Polynomial ℂ) =
      ∏ χ : Gal(E/ℚ) →* ℂˣ, (1 - Polynomial.C
        ((primitiveCharacter (MulChar.ofUnitHom (χ.comp (E.cyclotomicArtin N)))) p) *
          Polynomial.X) := by
  have := Fact.mk hp
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  let f := E.cyclotomicArtin N
  obtain ⟨σ, hσ⟩ := f.frobeniusCoset_nonempty hp 1
  have h0 := Ideal.span_singleton_natCast_ne_bot (R := ℤ) hp.ne_zero
  refine prod_one_sub_X_pow_of_order f hp hσ _ (fun P : Ideal (𝓞 E) ↦ P.inertiaDeg ℤ) ?_ ?_
  · intro P hP
    obtain ⟨_, _⟩ := (mem_primesOverFinset_iff h0 (𝓞 E)).mp hP
    exact E.inertiaDeg_eq_orderOf_frobeniusCoset P hσ
  · rw [← Set.ncard_coe_finset, coe_primesOverFinset h0]
    exact E.ncard_primesOver_mul_orderOf_frobeniusCoset hσ

/-- The ideal-counting arithmetic function is the Dirichlet convolution of the primitive
characters obtained from the Galois characters of the subfield. -/
theorem normCoeff_one_eq_prod_cyclotomicArtin :
    normCoeff E 1 =
      ∏ χ : Gal(E/ℚ) →* ℂˣ, toArithmeticFunction
        ((primitiveCharacter (MulChar.ofUnitHom (χ.comp (E.cyclotomicArtin N)))) ·) := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_forall_bellSeries_eq
    isMultiplicative_one.normCoeff
    (ArithmeticFunction.isMultiplicative_finsetProd _ _ fun χ _ ↦
      DirichletCharacter.isMultiplicative_toArithmeticFunction _)).mpr fun p hp ↦ ?_
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
    (E.prod_one_sub_X_pow_inertiaDeg_eq_prod_cyclotomicArtin (N := N) hp)
  simp only [map_prod, map_pow, map_sub, map_one, map_mul,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C] at h
  have hbell :=
    TauCeti.IdealArithmeticFunction.bellSeries_normCoeff_one_mul_prod_one_sub_X_pow E hp
  rw [h] at hbell
  refine inv_unique ((mul_comm _ _).trans hbell) ?_
  rw [mul_comm, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun χ _ ↦
    bellSeries_toArithmeticFunction_mul_one_sub_C_mul_X hp _

/-- For a positive norm, the Dirichlet convolution counts all integral ideals of that norm. -/
theorem dedekindZetaCoeff_eq_prod_cyclotomicArtin {k : ℕ} (hk : k ≠ 0) :
    (dedekindZetaCoeff E k : ℂ) =
      (∏ χ : Gal(E/ℚ) →* ℂˣ, toArithmeticFunction
        ((primitiveCharacter (MulChar.ofUnitHom (χ.comp (E.cyclotomicArtin N)))) ·)) k := by
  have h := congr($(E.normCoeff_one_eq_prod_cyclotomicArtin (N := N)) k)
  simpa [normCoeff_one_apply, hk] using h

/-- Factorization of the Dedekind series of a cyclotomic subfield on `1 < s.re`. -/
theorem dedekindZeta_eq_prod_LFunction_cyclotomicArtin {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta E s =
      ∏ χ : Gal(E/ℚ) →* ℂˣ,
        (primitiveCharacter (MulChar.ofUnitHom (χ.comp (E.cyclotomicArtin N)))).LFunction s := by
  rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one, E.normCoeff_one_eq_prod_cyclotomicArtin
    (N := N)]
  exact (ArithmeticFunction.LSeriesHasSum_prod
    (fun χ _ ↦ DirichletCharacter.LSeriesHasSum_toArithmeticFunction _ hs)).LSeries_eq

end IntermediateField
