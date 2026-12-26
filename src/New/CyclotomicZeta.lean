module

public import Lib.CyclotomicZeta.Factorial
public import New.Main
import TauCeti.Analysis.Meromorphic.Order

/-!
# Cyclotomic consequences of the Dirichlet zero theorem

The main proof enters only through `New.grh` and `New.zeros_on_line`. In particular, the
factorial criterion is an equivalence of statements proved before invoking the zero theorem.

For the Dedekind zeta function we use Tau Ceti's meromorphic continuation. Its representative
at a pole is not a test for a zero, so the global statement uses meromorphic order.
-/

public section

open DirichletCharacter Filter TauCeti.LFunctions

namespace CyclotomicZeta

variable {s : ℂ} {n a b : ℕ} [NeZero n]

/-- For each point off the line in the open strip, it is enough to find arbitrarily
large factorial levels where the Dedekind zeta function does not vanish at that point. -/
theorem grh_iff_factorial :
    DirichletLZerosOnLine ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
      ∃ᶠ k : ℕ in atTop, dedekindZetaC (CyclotomicField k.factorial ℚ) s ≠ 0 := by
  constructor
  · intro h z hz hz' hn
    have h1 : z ≠ 1 := fun e ↦ by simp [e] at hz'
    exact (factorial_test hz h1).mpr fun m _ χ he ↦ hn (h m χ z hz hz' he)
  · intro h m _ χ z hz hz' he
    have h1 : z ≠ 1 := fun e ↦ by simp [e] at hz'
    by_contra hn
    exact (factorial_test hz h1).mp (h z hz hz' hn) m χ he

/-- A primitive character has no additional zeros on the imaginary axis. To the
left of the strip, a zero can only come from the corresponding archimedean factor. -/
private theorem primitive_zero {χ : DirichletCharacter ℂ n} (hp : χ.IsPrimitive)
    (h1 : χ ≠ 1 ∨ s ≠ 1) (hz : χ.LFunction s = 0) :
    s.re = 1 / 2 ∨ ∃ j : ℕ, s = -(j : ℂ) := by
  rcases lt_or_ge 0 s.re with h | h
  · rcases lt_or_ge s.re 1 with hu | hu
    · exact .inl (New.zeros_on_line New.grh n χ s h hu hz)
    · exact (χ.LFunction_ne_zero_of_one_le_re h1 hu hz).elim
  right
  have hΓ := ((χ.LFunction_eq_zero_iff_of_re_nonpos hp h).mp hz).1
  rcases χ.even_or_odd with he | ho
  · obtain ⟨j, hj⟩ := (gammaFactor_eq_zero_iff_of_even he).mp hΓ
    exact ⟨2 * j, by simpa using hj⟩
  · obtain ⟨j, hj⟩ := (gammaFactor_eq_zero_iff_of_odd ho).mp hΓ
    refine ⟨2 * j + 1, ?_⟩
    push_cast
    linear_combination hj

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]

include n in
/-- For a cyclotomic field over the rationals, every zero other than the possible
trivial zeros at nonpositive integers has real part one half. -/
theorem dedekind_zero (hs : s ≠ 1) (hz : dedekindZetaC K s = 0) :
    s.re = 1 / 2 ∨ ∃ j : ℕ, s = -(j : ℂ) := by
  rw [continued_eq (n := n) hs, zeta, Finset.prod_eq_zero_iff] at hz
  obtain ⟨χ, _, hχ⟩ := hz
  exact primitive_zero χ.primitiveCharacter_isPrimitive (.inr hs) hχ

include n in
/-- The same classification in terms of signed order, valid even at the pole. -/
theorem dedekind_order_pos (hz : 0 < meromorphicOrderAt (dedekindZetaC K) s) :
    s.re = 1 / 2 ∨ ∃ j : ℕ, s = -(j : ℂ) := by
  have hs : s ≠ 1 := by
    rintro rfl
    rw [order_one (n := n)] at hz
    exact absurd hz (by decide)
  apply dedekind_zero (K := K) (n := n) hs
  rw [continued_eq (n := n) hs]
  rw [meromorphicOrderAt_congr (continued_germ (n := n) s)] at hz
  exact (analyticAt_prod_LFunction_primitiveCharacter n hs).meromorphicOrderAt_pos_iff_eq_zero.mp hz

include n in
/-- **The extended Riemann hypothesis for every cyclotomic field** in the open strip. -/
theorem dedekind_strip (hl : 0 < s.re) (hu : s.re < 1) (hz : dedekindZetaC K s = 0) :
    s.re = 1 / 2 := by
  have hs : s ≠ 1 := fun h ↦ by simp [h] at hu
  refine (dedekind_zero (K := K) (n := n) hs hz).resolve_right ?_
  rintro ⟨j, rfl⟩
  rw [Complex.neg_re, Complex.natCast_re] at hl
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg j))) hl

/-- The entire quotient after removing both sublevels has no zeros off the line
except possibly at nonpositive integers. This also applies to a single sublevel. -/
theorem extra_zero (hz : extra n a b s = 0) :
    s.re = 1 / 2 ∨ ∃ j : ℕ, s = -(j : ℂ) := by
  rw [extra, Finset.prod_eq_zero_iff] at hz
  obtain ⟨χ, hχ, h⟩ := hz
  exact primitive_zero χ.primitiveCharacter_isPrimitive
    (.inl (primitive_ne_one (Finset.mem_filter.mp hχ).2.1)) h

/-- The excess in the two-level multiplicity inequality is supported on the
critical line and the nonpositive integers. -/
theorem strict_gap [NeZero a] [NeZero b] (ha : a ∣ n) (hb : b ∣ n)
    (h : ord a s + ord b s < ord n s + ord (a.gcd b) s) :
    s.re = 1 / 2 ∨ ∃ j : ℕ, s = -(j : ℂ) := by
  obtain ⟨χ, hχ, hz⟩ := (ord_lt_iff ha hb s).mp h
  exact extra_zero (n := n) (a := a) (b := b)
    (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩) hz)

/-- The factorial test holds unconditionally by the project's Dirichlet theorem. -/
theorem factorial_nonvanishing (hl : 0 < s.re) (hu : s.re < 1) (hs : s.re ≠ 1 / 2) :
    ∃ᶠ k : ℕ in atTop, dedekindZetaC (CyclotomicField k.factorial ℚ) s ≠ 0 :=
  grh_iff_factorial.mp (New.zeros_on_line New.grh) s hl hu hs

end CyclotomicZeta
