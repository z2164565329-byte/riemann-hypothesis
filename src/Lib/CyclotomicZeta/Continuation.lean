module

public import Lib.CyclotomicZeta.EulerProduct
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.Analysis.Meromorphic.Order

/-!
# Cyclotomic zeta as a meromorphic function

The link to Tau Ceti's canonical continuation only uses equality in the region of absolute
convergence. This gives a direct Euler product route to the factorization in
`TauCeti.NumberTheory.LFunctions.DedekindZeta.Cyclotomic`. We keep the punctured germs for
comparisons of multiplicities, since pointwise values at the pole do not give its order.
-/

public section

noncomputable section

open DirichletCharacter Finset NumberField Filter
open scoped Topology Classical
open TauCeti TauCeti.LFunctions

namespace CyclotomicZeta

variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K]

private theorem analytic_right : AnalyticOnNhd ℂ (zeta n) {s | 1 < s.re} := by
  intro z hz
  apply analyticAt_prod_LFunction_primitiveCharacter n
  rintro rfl
  simp at hz

private theorem agree_right : Set.EqOn (zeta n) (dedekindZeta K) {s | 1 < s.re} :=
  fun _ hz ↦ (dedekindZeta_eq hz).symm

/-- The Euler product determines the germs at all points, including the pole. -/
theorem continued_germ (s : ℂ) : dedekindZetaC K =ᶠ[𝓝[≠] s] zeta n := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_eventuallyEq (meromorphic_prod_LFunction_primitiveCharacter n)
    analytic_right agree_right s

/-- Outside the pole, the continued function agrees pointwise with the product. -/
theorem continued_eq {s : ℂ} (hs : s ≠ 1) : dedekindZetaC K s = zeta n s := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_apply (meromorphic_prod_LFunction_primitiveCharacter n)
    analytic_right agree_right (analyticAt_prod_LFunction_primitiveCharacter n hs)

/-- Count multiplicities even when distinct characters have a common zero. -/
theorem order_eq_sum (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC K) s =
      ∑ χ : DirichletCharacter ℂ n, meromorphicOrderAt χ.primitiveCharacter.LFunction s := by
  rw [meromorphicOrderAt_congr (continued_germ (n := n) s)]
  exact meromorphicOrderAt_fun_prod fun χ _ ↦ χ.primitiveCharacter.meromorphic_LFunction s

/-- The residue, with its class number and regulator normalization, is the product over
the nonprincipal characters evaluated at one. -/
theorem residue_eq :
    (dedekindZeta_residue K : ℂ) =
      ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction 1 := by
  have h := (differentiable_prod_LFunction_primitiveCharacter_ne_one n).continuous
  have hc := (h.comp Complex.continuous_ofReal).tendsto (1 : ℝ)
  simp only [Function.comp_apply, Complex.ofReal_one] at hc
  have hp := TauCeti.tendsto_sub_one_mul_riemannZeta_nhdsGT.mul
    (hc.mono_left nhdsWithin_le_nhds)
  rw [one_mul] at hp
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) hp ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  dsimp only [Function.comp_apply]
  rw [dedekindZeta_eq (n := n) hx', zeta,
    prod_LFunction_primitiveCharacter_eq_riemannZeta_mul, mul_assoc]

include n

/-- The limit in the class number formula holds along every complex approach to the pole. -/
theorem tendsto_residue :
    Tendsto (fun s : ℂ ↦ (s - 1) * dedekindZetaC K s) (𝓝[≠] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
  rw [residue_eq (n := n)]
  have h := (differentiable_prod_LFunction_primitiveCharacter_ne_one n).continuous.tendsto 1
  have hp := riemannZeta_residue_one.mul (h.mono_left nhdsWithin_le_nhds)
  rw [one_mul] at hp
  refine hp.congr' ?_
  filter_upwards [continued_germ (K := K) (n := n) 1] with s hs
  rw [hs, zeta, prod_LFunction_primitiveCharacter_eq_riemannZeta_mul, mul_assoc]

/-- Nonvanishing of the class number formula shows the pole is simple. -/
theorem order_one : meromorphicOrderAt (dedekindZetaC K) 1 = -1 := by
  have h : (dedekindZeta_residue K : ℂ) ≠ 0 := by
    exact_mod_cast dedekindZeta_residue_ne_zero K
  simpa using (meromorphic_dedekindZetaC K 1).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    h (tendsto_residue (n := n) (K := K))

end CyclotomicZeta
