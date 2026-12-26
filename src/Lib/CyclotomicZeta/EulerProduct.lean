module

public import Lib.CyclotomicZeta.Local
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Factorization of the Dedekind zeta function of a cyclotomic field

We use the primitive representative of every character. The Euler products then agree
at every rational prime, even when the chosen level is not the conductor of the field.
-/

@[expose] public section

noncomputable section

open DirichletCharacter Finset NumberField IsDedekindDomain TauCeti TauCeti.NumberField

namespace CyclotomicZeta

variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [NumberField K]

/-- The product uses each character at its own conductor. Only its agreement with the
Dirichlet series on the open half-plane of absolute convergence is asserted here. -/
def zeta (n : ℕ) [NeZero n] (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ n,
    @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

/-- A finite partition of each partial product, indexed by the rational prime below
each prime ideal. No choice of an ordering of the primes is involved. -/
private theorem group_fibers {α β : Type*} (b : α → β) (u : β → Finset α)
    (hu : ∀ x i, x ∈ u i ↔ b x = i) {f : α → ℂ} {a : ℂ} (hf : HasProd f a) :
    HasProd (fun i ↦ ∏ x ∈ u i, f x) a := by
  classical
  refine hf.hasProd_of_prod_eq fun t ↦ ⟨t.image b, fun s hs ↦ ⟨s.biUnion u, ?_, ?_⟩⟩
  · exact fun x hx ↦ mem_biUnion.mpr ⟨b x, hs (mem_image_of_mem b hx), (hu x _).mpr rfl⟩
  · apply prod_biUnion
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy ↦ hij (((hu x i).mp hx).symm.trans ((hu x j).mp hy))

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The ideal-indexed Euler product grouped over the primes of the rational integers. -/
theorem hasProd_over_primes {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ∏ P ∈ heightOneSpectrumPrimesOverFinset K p,
      (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) := by
  let b (P : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
    ⟨rationalPrimeBelow P, prime_rationalPrimeBelow P⟩
  refine group_fibers b (fun p ↦ heightOneSpectrumPrimesOverFinset K p) ?_
    (dedekindZeta_eulerProduct_hasProd (K := K) hs)
  intro P p
  rw [mem_heightOneSpectrumPrimesOverFinset_iff, ← Nat.Primes.coe_nat_inj]
  change (p.val : 𝓞 K) ∈ P.asIdeal ↔ rationalPrimeBelow P = p.val
  rw [← Nat.prime_dvd_prime_iff_eq (prime_rationalPrimeBelow P) p.property]
  exact_mod_cast P.intCast_mem_asIdeal_iff (p.val : ℤ)

variable [IsCyclotomicExtension {n} ℚ K]

/-- The splitting law identifies the two local products. Write the level as `p ^ k * m`
with `p ∤ m`. There are `φ(m) / f` primes of norm `p ^ f`, with `f` the order of `p` mod `m`. -/
theorem eulerFactor (p : Nat.Primes) (s : ℂ) :
    (∏ P ∈ heightOneSpectrumPrimesOverFinset K p,
      (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹) =
    ∏ χ : DirichletCharacter ℂ n, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))⁻¹ := by
  have hn := (Nat.ordProj_mul_ordCompl_eq_self n p.val).symm
  have hm := Nat.not_dvd_ordCompl p.property (NeZero.ne n)
  have hg := ncard_primesOver_mul_orderOf_eq_totient_of_eq_pow_mul (K := K) hn hm
  rw [← card_heightOneSpectrumPrimesOverFinset_eq_ncard] at hg
  rw [prod_inv_distrib, prod_inv_distrib, prod_primitive p.property hn hm hg, ← prod_const]
  congr 1
  refine prod_congr rfl fun P hP ↦ ?_
  have := liesOver_of_mem_heightOneSpectrumPrimesOverFinset hP
  rw [absNorm_eq_pow_orderOf hn hm P.asIdeal, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- **Cyclotomic factorization** on `Re s > 1`. Using primitive representatives removes
any need to discard finitely many Euler factors or assume the level is minimal. -/
theorem dedekindZeta_eq {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s = zeta n s := by
  have h := hasProd_over_primes (K := K) hs
  simp_rw [eulerFactor (n := n)] at h
  refine h.unique (hasProd_prod (fun χ _ ↦ ?_))
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [LFunction_eq_LSeries _ hs]
  exact LSeries_eulerProduct_hasProd χ.primitiveCharacter hs

end CyclotomicZeta
