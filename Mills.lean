/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import CubePrimes
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.ModEq

/-!
# The least prime-representing constant for all integral powers at least three

At each step take the smallest prime strictly greater than the previous prime
raised to the k-th power. The prime between consecutive powers makes the root
intervals nested. Strict nesting at the upper end is needed because the floor
uses a half-open interval. The greedy rule proves minimality separately.

The case k = 3 is Mills' constant. See C. K. Caldwell and Y. Cheng, *Determining
Mills' constant and a note on Honaker's problem*, J. Integer Seq. 8 (2005),
Article 05.4.1. The input about primes is furnished by `CubePrimes`.
-/

@[expose] public section

open Real Set

namespace Mills

/-- The least prime strictly larger than n. -/
def after (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (n + 1))

theorem lt_after (n : ℕ) : n < after n := (Nat.find_spec (Nat.exists_infinite_primes (n + 1))).1

theorem prime_after (n : ℕ) : (after n).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (n + 1))).2

theorem after_le {n p : ℕ} (h : n < p) (hp : p.Prime) : after n ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (n + 1)) ⟨h, hp⟩

/-- Start with two and always take the least prime past the previous k-th power. -/
noncomputable def term (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | n + 1 => after (term k n ^ k)

theorem prime_term (k n : ℕ) : (term k n).Prime := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact prime_after _

theorem pow_lt_term_succ (k n : ℕ) : term k n ^ k < term k (n + 1) :=
  lt_after _

/-- The upper endpoint cannot miss the next prime by just one, since
`(p+1)^k - 1` is divisible by p. -/
theorem term_succ_add_one_lt {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    term k (n + 1) + 1 < (term k n + 1) ^ k := by
  have hp := prime_term k n
  obtain ⟨q, hq, hlo, hhi⟩ := PrimePowers.consecutive hp.pos hk
  have h : term k (n + 1) < (term k n + 1) ^ k :=
    lt_of_le_of_lt (after_le hlo hq) hhi
  refine lt_of_le_of_ne h fun he ↦ ?_
  have hmod := ((dvd_refl (term k n)).modEq_zero_nat.add_right 1).pow k
  rw [← he, zero_add, one_pow] at hmod
  have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1
    (show term k (n + 1) + 1 ≡ 0 + 1 [MOD term k n] from hmod))
  have hlt := (Nat.le_self_pow (by omega : k ≠ 0) (term k n)).trans_lt
    (pow_lt_term_succ k n)
  exact ((prime_term k (n + 1)).eq_one_or_self_of_dvd _ hd).elim hp.ne_one hlt.ne

/-- The positive root at stage n, whose exponent is k^(n+1). -/
noncomputable def root (k n a : ℕ) : ℝ := (a : ℝ) ^ ((k ^ (n + 1) : ℕ) : ℝ)⁻¹

theorem root_nonneg (k n a : ℕ) : 0 ≤ root k n a := by unfold root; positivity

theorem root_pow {k : ℕ} (hk : 0 < k) (n a : ℕ) :
    root k n a ^ (k ^ (n + 1)) = (a : ℝ) :=
  rpow_inv_natCast_pow (by positivity) (by positivity)

theorem root_mono {k : ℕ} (hk : 0 < k) (n : ℕ) : StrictMono (root k n) := by
  intro a b hab
  apply (pow_lt_pow_iff_left₀ (root_nonneg _ _ _) (root_nonneg _ _ _)
    (by positivity : k ^ (n + 1) ≠ 0)).mp
  rw [root_pow hk, root_pow hk]
  exact_mod_cast hab

theorem root_succ {k : ℕ} (hk : 0 < k) (n a : ℕ) :
    root k (n + 1) (a ^ k) = root k n a := by
  apply (pow_left_inj₀ (root_nonneg _ _ _) (root_nonneg _ _ _)
    (by positivity : k ^ (n + 1 + 1) ≠ 0)).mp
  rw [root_pow hk, pow_succ k (n + 1), pow_mul, root_pow hk, Nat.cast_pow]

noncomputable def lower (k n : ℕ) := root k n (term k n)
noncomputable def upper (k n : ℕ) := root k n (term k n + 1)

theorem lower_strictMono {k : ℕ} (hk : 0 < k) : StrictMono (lower k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold lower
  rw [← root_succ hk n]
  exact root_mono hk _ (pow_lt_term_succ k n)

theorem upper_strictAnti {k : ℕ} (hk : 3 ≤ k) : StrictAnti (upper k) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hk₀ : 0 < k := by omega
  unfold upper
  rw [← root_succ hk₀ n]
  exact root_mono hk₀ _ (term_succ_add_one_lt hk n)

theorem lower_lt_upper {k : ℕ} (hk : 3 ≤ k) (n m : ℕ) : lower k n < upper k m := by
  have h (i : ℕ) : lower k i < upper k i := root_mono (by omega : 0 < k) i (Nat.lt_succ_self _)
  rcases le_total n m with hn | hm
  · exact ((lower_strictMono (by omega : 0 < k)).monotone hn).trans_lt (h m)
  · exact (h n).trans_le ((upper_strictAnti hk).antitone hm)

/-- The supremum of the lower endpoints for the least-prime recursion. -/
noncomputable def constant (k : ℕ) : ℝ := sSup (range (lower k))

theorem lower_le_constant {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : lower k n ≤ constant k :=
  le_csSup ⟨upper k 0, by rintro _ ⟨m, rfl⟩; exact (lower_lt_upper hk m 0).le⟩ (mem_range_self n)

theorem constant_lt_upper {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : constant k < upper k n := by
  refine lt_of_le_of_lt ?_ (upper_strictAnti hk (Nat.lt_succ_self n))
  apply csSup_le (range_nonempty _)
  rintro _ ⟨m, rfl⟩
  exact (lower_lt_upper hk m (n + 1)).le

theorem one_lt_constant {k : ℕ} (hk : 3 ≤ k) : 1 < constant k := by
  have h : root k 0 1 < root k 0 (term k 0) :=
    root_mono (by omega : 0 < k) 0 (prime_term k 0).one_lt
  have h₁ : root k 0 1 = 1 := by simp [root]
  rw [h₁] at h
  exact h.trans_le (lower_le_constant hk 0)

/-- The entire infinite list is recovered by taking powers and flooring. -/
theorem floor_constant {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    ⌊constant k ^ (k ^ (n + 1))⌋₊ = term k n := by
  have hp : 0 < constant k := zero_lt_one.trans (one_lt_constant hk)
  have hk₀ : 0 < k := by omega
  have hl := pow_le_pow_left₀ (root_nonneg k n (term k n)) (lower_le_constant hk n)
    (k ^ (n + 1))
  have hu := pow_lt_pow_left₀ (constant_lt_upper hk n) hp.le
    (by positivity : k ^ (n + 1) ≠ 0)
  unfold upper at hu
  rw [root_pow hk₀] at hl hu
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hl, by simpa using hu⟩

/-- The set of candidates, indexed starting at exponent k, not at exponent one. -/
def candidates (k : ℕ) := {x : ℝ | 1 < x ∧ ∀ n : ℕ, 0 < n → Nat.Prime ⌊x ^ (k ^ n)⌋₊}

theorem term_le_floor {x : ℝ} {k : ℕ} (hk : 3 ≤ k) (hx : x ∈ candidates k) (n : ℕ) :
    term k n ≤ ⌊x ^ (k ^ (n + 1))⌋₊ := by
  have h₀ : 0 < x := zero_lt_one.trans hx.1
  induction n with
  | zero => exact (hx.2 1 (by decide)).two_le
  | succ n ih =>
    apply after_le _ (hx.2 _ (by omega))
    have hp := (Nat.le_floor_iff (by positivity)).mp ih
    have hl : term k n ^ k ≤ ⌊x ^ (k ^ (n + 1 + 1))⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), Nat.cast_pow, pow_succ k (n + 1), pow_mul]
      exact pow_le_pow_left₀ (by positivity) hp _
    exact lt_of_le_of_ne hl (fun h ↦ Nat.Prime.not_prime_pow (by omega : 2 ≤ k)
      (h.symm ▸ hx.2 (n + 1 + 1) (by omega)))

/-- The prime-representing constant constructed above is the least possible one. -/
theorem isLeast_constant {k : ℕ} (hk : 3 ≤ k) : IsLeast (candidates k) (constant k) := by
  constructor
  · refine ⟨one_lt_constant hk, ?_⟩
    rintro (_ | n) hn
    · omega
    rw [floor_constant hk]
    exact prime_term _ _
  · intro x hx
    have hp := zero_lt_one.trans hx.1
    apply csSup_le (range_nonempty _)
    rintro _ ⟨n, rfl⟩
    apply (pow_le_pow_iff_left₀ (root_nonneg _ _ _) hp.le
      (pow_ne_zero (n + 1) (by omega : k ≠ 0))).mp
    rw [root_pow (by omega : 0 < k)]
    exact (Nat.le_floor_iff (by positivity)).mp (term_le_floor hk hx n)

/-- **Mills' theorem**, with a least witness and every positive exponent index. -/
theorem mills : ∃ A : ℝ, IsLeast {x : ℝ | 1 < x ∧
    ∀ n : ℕ, 0 < n → Nat.Prime ⌊x ^ (3 ^ n)⌋₊} A :=
  ⟨constant 3, isLeast_constant le_rfl⟩

end Mills
