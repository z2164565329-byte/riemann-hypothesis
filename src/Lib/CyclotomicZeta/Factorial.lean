module

public import Lib.CyclotomicZeta.Tower
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.Analysis.Meromorphic.Order

/-!
# Detecting Dirichlet zeros in one tower

If each positive modulus divides every sufficiently late level, a zero at a fixed
point persists. Conversely, a single vanishing level already supplies a Dirichlet
character. In particular, levels `k!` detect all characters, including imprimitive ones.
-/

public section

open DirichletCharacter Finset Filter TauCeti.LFunctions

namespace CyclotomicZeta

variable {s : ℂ}

/-- At a regular point, positive order detects a zero of the canonical continuation. -/
theorem ord_pos_iff (n : ℕ) [NeZero n] (hs : s ≠ 1) :
    0 < ord n s ↔ dedekindZetaC (CyclotomicField n ℚ) s = 0 := by
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  rw [ord, meromorphicOrderAt_congr (continued_germ (n := n) s), continued_eq (n := n) hs]
  exact (analyticAt_prod_LFunction_primitiveCharacter n hs).meromorphicOrderAt_pos_iff_eq_zero

/-- In the open right half-plane, outside the pole, one may test the characters at
the stated level directly. The Euler factors removed by induction cannot vanish here. -/
theorem ord_pos_iff_character (n : ℕ) [NeZero n] (h : 0 < s.re) (hs : s ≠ 1) :
    0 < ord n s ↔ ∃ χ : DirichletCharacter ℂ n, χ.LFunction s = 0 := by
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  rw [ord_pos_iff n hs, continued_eq (n := n) hs, zeta, prod_eq_zero_iff]
  simp only [mem_univ, true_and, LFunction_primitiveCharacter_eq_zero_iff _ h (.inr hs)]

variable {u : ℕ → ℕ}

/-- Persistence of every multiplicity threshold. There is no need for successive
levels to divide one another. -/
theorem eventually_order_iff (hu : ∀ k, 0 < u k)
    (hd : ∀ n : ℕ, 0 < n → ∀ᶠ k in atTop, n ∣ u k) (s : ℂ) (r : WithTop ℤ) :
    (∀ᶠ k in atTop, r ≤ ord (u k) s) ↔ ∃ n : ℕ, 0 < n ∧ r ≤ ord n s := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists
    exact ⟨u k, hu k, hk⟩
  · rintro ⟨n, hn, h⟩
    have : NeZero n := ⟨hn.ne'⟩
    filter_upwards [hd n hn] with k hk
    have : NeZero (u k) := ⟨(hu k).ne'⟩
    exact h.trans (ord_mono hk s)

/-- A zero of any Dirichlet L-function forces a zero at every sufficiently late level,
and any one of those zeros gives a character back. -/
theorem eventually_zero_iff (hu : ∀ k, 0 < u k)
    (hd : ∀ n : ℕ, 0 < n → ∀ᶠ k in atTop, n ∣ u k) (h : 0 < s.re) (hs : s ≠ 1) :
    (∀ᶠ k in atTop, dedekindZetaC (CyclotomicField (u k) ℚ) s = 0) ↔
      ∃ (n : ℕ) (hn : NeZero n) (χ : DirichletCharacter ℂ n), @LFunction n hn χ s = 0 := by
  constructor
  · intro he
    obtain ⟨k, hk⟩ := he.exists
    have hn : NeZero (u k) := ⟨(hu k).ne'⟩
    exact ⟨u k, hn, (ord_pos_iff_character _ h hs).mp ((ord_pos_iff _ hs).mpr hk)⟩
  · rintro ⟨m, hm, χ, hχ⟩
    have hpos := (ord_pos_iff_character m h hs).mpr ⟨χ, hχ⟩
    filter_upwards [hd m (NeZero.pos m)] with k hk
    have : NeZero (u k) := ⟨(hu k).ne'⟩
    exact (ord_pos_iff (u k) hs).mp (hpos.trans_le (ord_mono hk s))

/-- Testing nonvanishing at arbitrarily late factorial levels is equivalent to testing
all characters at the single point `s`. The threshold may depend on `s`. -/
theorem factorial_test (h : 0 < s.re) (hs : s ≠ 1) :
    (∃ᶠ k : ℕ in atTop, dedekindZetaC (CyclotomicField k.factorial ℚ) s ≠ 0) ↔
      ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.LFunction s ≠ 0 := by
  have hd : ∀ n : ℕ, 0 < n → ∀ᶠ k : ℕ in atTop, n ∣ k.factorial :=
    fun n hn ↦ (eventually_ge_atTop n).mono fun _ hk ↦ Nat.dvd_factorial hn hk
  rw [← not_eventually, eventually_zero_iff Nat.factorial_pos hd h hs]
  simp only [not_exists]

end CyclotomicZeta
