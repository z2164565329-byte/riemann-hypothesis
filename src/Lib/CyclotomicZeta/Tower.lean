module

public import Lib.CyclotomicZeta.Relative
import TauCeti.Analysis.Meromorphic.Order

/-!
# Multiplicity inequalities for cyclotomic zeta functions

At a given point, the order at a higher level is at least the order at a divisor.
For two divisors, subtracting their common contribution once gives a sharper lower
bound. The excess counts the zeros of the remaining primitive factors with multiplicity.

We use the canonical continued Dedekind zeta functions. The identities of meromorphic
orders are valid over the entire plane, including at the simple pole.
-/

@[expose] public section

noncomputable section

open TauCeti.LFunctions Filter NumberField
open scoped Topology

namespace CyclotomicZeta

variable {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]

-- Use the rational algebra structure supplied by the number field instance.
local instance (k : ℕ) [NeZero k] : IsCyclotomicExtension {k} ℚ (CyclotomicField k ℚ) :=
  CyclotomicField.isCyclotomicExtension k ℚ

/-- Signed multiplicity in the cyclotomic field, taking value `-1` at the pole. -/
abbrev ord (n : ℕ) (s : ℂ) := meromorphicOrderAt (dedekindZetaC (CyclotomicField n ℚ)) s

/-- A simple pole rules out an identically zero continuation. -/
theorem ord_ne_top (n : ℕ) [NeZero n] (s : ℂ) : ord n s ≠ ⊤ := by
  have hm := (meromorphic_dedekindZetaC (CyclotomicField n ℚ)).meromorphicOn (s := Set.univ)
  refine hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (1 : ℂ)) (Set.mem_univ s) ?_
  rw [order_one (n := n)]
  exact WithTop.coe_ne_top (a := (-1 : ℤ))

private theorem ord_zeta (n : ℕ) [NeZero n] (s : ℂ) :
    ord n s = meromorphicOrderAt (zeta n) s :=
  meromorphicOrderAt_congr (continued_germ s)

private theorem meromorphic_zeta (n : ℕ) [NeZero n] : Meromorphic (zeta n) :=
  DirichletCharacter.meromorphic_prod_LFunction_primitiveCharacter n

/-- In a tower the additional multiplicity is the vanishing order of an entire factor. -/
theorem ord_relative (ha : a ∣ n) (s : ℂ) :
    ord n s = ord a s + meromorphicOrderAt (extra n a a) s := by
  rw [ord_zeta, ord_zeta, show zeta n = zeta a * extra n a a from funext (zeta_relative ha)]
  exact meromorphicOrderAt_mul (meromorphic_zeta a s)
    ((differentiable_extra n a a).analyticAt s).meromorphicAt

/-- Multiplicities cannot decrease along divisibility of levels. -/
theorem ord_mono (ha : a ∣ n) (s : ℂ) : ord a s ≤ ord n s := by
  rw [ord_relative ha]
  exact le_add_of_nonneg_right ((differentiable_extra n a a).analyticAt s).meromorphicOrderAt_nonneg

/-- Exact inclusion-exclusion for the multiplicities of the two sublevels. -/
theorem ord_pair (ha : a ∣ n) (hb : b ∣ n) (s : ℂ) :
    ord n s + ord (a.gcd b) s = ord a s + ord b s + meromorphicOrderAt (extra n a b) s := by
  have h : zeta n * zeta (a.gcd b) = zeta a * zeta b * extra n a b := funext (zeta_pair ha hb)
  simp only [ord_zeta]
  rw [← meromorphicOrderAt_mul (meromorphic_zeta n s) (meromorphic_zeta _ s), h,
    meromorphicOrderAt_mul ((meromorphic_zeta a s).mul (meromorphic_zeta b s))
      ((differentiable_extra n a b).analyticAt s).meromorphicAt,
    meromorphicOrderAt_mul (meromorphic_zeta a s) (meromorphic_zeta b s)]

/-- Supermodularity of the order on the divisibility lattice. The upper level can be any
common multiple, in particular the least common multiple. -/
theorem ord_supermodular (ha : a ∣ n) (hb : b ∣ n) (s : ℂ) :
    ord a s + ord b s ≤ ord n s + ord (a.gcd b) s := by
  rw [ord_pair ha hb]
  exact le_add_of_nonneg_right ((differentiable_extra n a b).analyticAt s).meromorphicOrderAt_nonneg

/-- On the divisibility lattice the join is lcm and the meet is gcd. -/
theorem ord_gcd_lcm (a b : ℕ) [NeZero a] [NeZero b] (s : ℂ) :
    ord a s + ord b s ≤ ord (a.lcm b) s + ord (a.gcd b) s := by
  have : NeZero (a.lcm b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  exact ord_supermodular (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_right a b) s

/-- Strictness detects a zero of a primitive character from neither sublevel. -/
theorem ord_lt_iff (ha : a ∣ n) (hb : b ∣ n) (s : ℂ) :
    ord a s + ord b s < ord n s + ord (a.gcd b) s ↔
      ∃ χ : DirichletCharacter ℂ n, (¬ χ.conductor ∣ a ∧ ¬ χ.conductor ∣ b) ∧
        χ.primitiveCharacter.LFunction s = 0 := by
  have h : ord a s + ord b s ≠ ⊤ := WithTop.add_ne_top.mpr ⟨ord_ne_top a s, ord_ne_top b s⟩
  rw [ord_pair ha hb]
  conv_lhs => lhs; rw [← add_zero (ord a s + ord b s)]
  rw [WithTop.add_lt_add_iff_left h,
    ((differentiable_extra n a b).analyticAt s).meromorphicOrderAt_pos_iff_eq_zero, extra,
    Finset.prod_eq_zero_iff]
  simp

/-- The positive class number expression for the cyclotomic field of level `n`. -/
abbrev residue (n : ℕ) := dedekindZeta_residue (CyclotomicField n ℚ)

private theorem limit_one (n : ℕ) [NeZero n] :
    Tendsto (fun s : ℂ ↦ (s - 1) * zeta n s) (𝓝[≠] 1) (𝓝 (residue n : ℂ)) := by
  refine (tendsto_residue (K := CyclotomicField n ℚ) (n := n)).congr' ?_
  filter_upwards [continued_germ (K := CyclotomicField n ℚ) (n := n) 1] with s hs
  rw [hs]

/-- At one, cancel the two poles using the limiting class number formulas. This
determines the value of the entire factor even though both products have poles. -/
theorem residue_pair (ha : a ∣ n) (hb : b ∣ n) :
    (residue n : ℂ) * residue (a.gcd b) = residue a * residue b * extra n a b 1 := by
  have h : Tendsto (extra n a b) (𝓝[≠] 1) (𝓝 (extra n a b 1)) :=
    ((differentiable_extra n a b).continuous.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq ((limit_one n).mul (limit_one (a.gcd b)))
    (((limit_one a).mul (limit_one b)).mul h) ?_
  filter_upwards with s
  rw [mul_mul_mul_comm, zeta_pair ha hb, mul_mul_mul_comm (s - 1) (zeta a s)]
  simp only [mul_assoc]

/-- The value at one is positive real, with an explicit quotient of class number expressions. -/
theorem extra_one (ha : a ∣ n) (hb : b ∣ n) :
    extra n a b 1 = ((residue n * residue (a.gcd b) / (residue a * residue b) : ℝ) : ℂ) := by
  have hu : residue a * residue b ≠ 0 :=
    mul_ne_zero (dedekindZeta_residue_ne_zero _) (dedekindZeta_residue_ne_zero _)
  push_cast
  refine (eq_div_iff ?_).mpr ?_
  · exact_mod_cast hu
  · rw [mul_comm, residue_pair ha hb]

/-- The remaining product has positive real value at the pole of the zeta functions. -/
theorem extra_one_pos (ha : a ∣ n) (hb : b ∣ n) :
    ∃ r : ℝ, 0 < r ∧ extra n a b 1 = r := by
  refine ⟨_, ?_, extra_one ha hb⟩
  exact div_pos (mul_pos (dedekindZeta_residue_pos _) (dedekindZeta_residue_pos _))
    (mul_pos (dedekindZeta_residue_pos _) (dedekindZeta_residue_pos _))

end CyclotomicZeta
