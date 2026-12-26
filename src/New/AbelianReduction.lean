/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
public import New.DedekindERH
public import New.AbelianFactorization
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.LFunctions.DedekindZeta.ZeroFree
import TauCeti.NumberTheory.NumberField.AutomorphismAction

/-!
# The extended Riemann hypothesis for abelian number fields

For a specified embedding of a number field into a cyclotomic field, the primitive L-functions
of the characters pulled back along the cyclotomic Artin map multiply to the continued
Dedekind zeta function away from its pole. In the open strip a product vanishes exactly when
one of its factors vanishes.

Kronecker–Weber gives the forward implication from Dirichlet GRH to Dedekind ERH for all
finite abelian extensions of the rationals. Full cyclotomic fields give the converse.
-/

public section

open Ideal NumberField DirichletCharacter
open TauCeti TauCeti.LFunctions

namespace TauCeti

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]

/-- A field isomorphism preserves the number of integral ideals of each absolute norm. -/
theorem dedekindZetaCoeff_eq_of_ringEquiv (e : K ≃+* F) (n : ℕ) :
    dedekindZetaCoeff K n = dedekindZetaCoeff F n := by
  rw [dedekindZetaCoeff_eq_ncard, dedekindZetaCoeff_eq_ncard, Set.ncard_ofPred, Set.ncard_ofPred]
  let f := RingOfIntegers.mapRingEquiv e
  refine Nat.card_congr (Equiv.subtypeEquiv f.idealComapOrderIso.symm.toEquiv ?_)
  intro I
  change absNorm I = n ↔ absNorm (Ideal.map (f : 𝓞 K →+* 𝓞 F) I) = n
  rw [Ideal.absNorm_map_of_ringEquiv]

/-- Isomorphic number fields have identical Dedekind zeta series. -/
theorem dedekindZeta_eq_of_ringEquiv (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  funext s
  simp only [dedekindZeta_eq_LSeries_dedekindZetaCoeff, dedekindZetaCoeff_eq_of_ringEquiv e]

end TauCeti

namespace TauCeti.LFunctions

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  {N : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ L]

/-- Factor the continuation using the Galois characters of the image of an embedding.
Passing to the primitive character restores the correct Euler factors at the level primes. -/
theorem dedekindZetaC_eq_prod_LFunction_of_cyclotomicEmbedding (e : K →ₐ[ℚ] L)
    {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s =
      ∏ χ : Gal(e.fieldRange/ℚ) →* ℂˣ,
        (primitiveCharacter (MulChar.ofUnitHom
          (χ.comp (e.fieldRange.cyclotomicArtin N)))).LFunction s := by
  let ψ := fun χ : Gal(e.fieldRange/ℚ) →* ℂˣ ↦
    primitiveCharacter (MulChar.ofUnitHom (χ.comp (e.fieldRange.cyclotomicArtin N)))
  have han : ∀ z ≠ (1 : ℂ), AnalyticAt ℂ (fun w ↦ ∏ χ, (ψ χ).LFunction w) z := by
    intro z hz
    simpa only [← Finset.prod_apply] using
      (Finset.univ.analyticAt_prod (f := fun i ↦ (ψ i).LFunction)
        fun i _ ↦ (ψ i).analyticAt_LFunction (.inl hz))
  symm
  refine eqOn_dedekindZetaC_of_eqOn_dedekindZeta K han ?_ hs
  intro z hz
  rw [dedekindZeta_eq_of_ringEquiv e.equivFieldRange.toRingEquiv]
  exact (e.fieldRange.dedekindZeta_eq_prod_LFunction_cyclotomicArtin (N := N) hz).symm

/-- Only the Dirichlet characters coming from the image field are needed for its ERH. -/
theorem dedekindERH_iff_dirichletGRH_of_cyclotomicEmbedding (e : K →ₐ[ℚ] L) :
    DedekindERH K ↔ ∀ χ : Gal(e.fieldRange/ℚ) →* ℂˣ,
      DirichletGRH (MulChar.ofUnitHom (χ.comp (e.fieldRange.cyclotomicArtin N))) := by
  let ψ := fun χ : Gal(e.fieldRange/ℚ) →* ℂˣ ↦
    primitiveCharacter (MulChar.ofUnitHom (χ.comp (e.fieldRange.cyclotomicArtin N)))
  rw [dedekindERH_iff_mem_Ioo]
  constructor
  · intro h χ
    rw [← dirichletGRH_primitiveCharacter_iff, dirichletGRH_iff_mem_Ioo]
    intro s hz hs
    apply h s hs
    rw [dedekindZetaC_eq_prod_LFunction_of_cyclotomicEmbedding (N := N) e
      (fun h1 ↦ by simp [h1] at hs)]
    exact Finset.prod_eq_zero (Finset.mem_univ χ) hz
  · intro h s hs hz
    rw [dedekindZetaC_eq_prod_LFunction_of_cyclotomicEmbedding (N := N) e
      (fun h1 ↦ by simp [h1] at hs), Finset.prod_eq_zero_iff] at hz
    obtain ⟨χ, -, hχ⟩ := hz
    exact (ψ χ).dirichletGRH_iff_mem_Ioo.mp
      (dirichletGRH_primitiveCharacter_iff _ |>.mpr (h χ)) s hχ hs

end TauCeti.LFunctions

/-- Dirichlet GRH implies Dedekind ERH for every abelian extension of the rationals. -/
theorem TauCeti.GRH.dedekindERH_of_isAbelianGalois (h : GRH)
    (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] : DedekindERH K := by
  obtain ⟨n, hn, ⟨e⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber K
  have : NeZero n := ⟨hn⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  rw [dedekindERH_iff_dirichletGRH_of_cyclotomicEmbedding (N := n) e]
  exact fun _ ↦ h.dirichletGRH _

/-- Dirichlet GRH is equivalent to Dedekind ERH for abelian number fields.
For the converse, it suffices to test the full cyclotomic fields. -/
theorem TauCeti.grh_iff_forall_dedekindERH_of_isAbelianGalois :
    GRH ↔ ∀ (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K], DedekindERH K := by
  refine ⟨fun h K _ _ _ ↦ h.dedekindERH_of_isAbelianGalois K, ?_⟩
  intro h
  rw [grh_def]
  intro n hn χ
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have := IsCyclotomicExtension.isAbelianGalois {n} ℚ (CyclotomicField n ℚ)
  have hK := (dedekindERH_iff_extendedRiemannHypothesis _).mp (h (CyclotomicField n ℚ))
  rw [NumberField.extendedRiemannHypothesis_iff,
    zeroFreeRightOf_dedekindZetaC_iff_forall_LFunction n (by norm_num)] at hK
  exact χ.dirichletGRH_iff_zeroFreeRightOf.mpr (hK χ)
