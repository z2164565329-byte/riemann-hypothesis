/-
Copyright (c) 2026 z2164565329-byte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: z2164565329-byte with OpenAI Codex
-/
module

public import Mills
public import Mathlib.NumberTheory.Real.Irrational
import MahlerPowers

/-!
# Irrationality of the least Mills constants and all their positive powers

The gap estimate in `primeAbove` gives an exponentially good integer approximation
to powers of the constant. If some positive power were rational, divide the exponents
by its index and apply the algebraic-coefficient version of Mahler's theorem in each
of the finitely many residue classes. Such an approximation would have to be exact,
which the strict nesting of the Mills intervals excludes.

See K. Saito, *Mills' constant is irrational*, arXiv:2404.19461v2, Theorems 1.1, 1.2
and the argument in §2. Here the prime gap bound comes from the community Lean
proof of RH. We do not need a transcendence criterion or a Pisot classification.
-/

public section

namespace Mills

open Real Filter

/-- All powers of a real number with a rational positive power satisfy the
exact-or-separated alternative. A fixed residue contributes a fixed algebraic factor. -/
private theorem eventually_separated {a ε : ℝ} (ha : 1 < a) (hε : 0 < ε)
    {m : ℕ} (hm : 0 < m) {r : ℚ} (hr : (r : ℝ) = a ^ m) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, a ^ n = z ∨ exp (-ε * n) < |a ^ n - z| := by
  have ha₀ := zero_lt_one.trans ha
  have hrat : IsAlgebraic ℚ a := IsAlgebraic.of_pow hm (hr ▸ isAlgebraic_ratCast ℚ r)
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hab : (r.num.natAbs : ℝ) / r.den = a ^ m := by
    calc
      _ = |(r : ℝ)| := by
        rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs, abs_of_pos hd]
      _ = _ := by rw [hr, abs_of_pos (by positivity)]
  have hpq : r.den < r.num.natAbs := by
    have h := (one_lt_div hd).mp (hab.trans_gt (one_lt_pow₀ ha hm.ne'))
    exact_mod_cast h
  have hu : ∀ᶠ t : ℕ in atTop, ∀ j ∈ Finset.range m, ∀ z : ℤ,
      a ^ j * (a ^ m) ^ t = z ∨ exp (-ε * t) < |a ^ j * (a ^ m) ^ t - z| := by
    refine (eventually_all_finset _).mpr fun j _ ↦ ?_
    simpa only [hab] using TauCeti.eventually_eq_or_exp_neg_lt_abs_sub_int hpq
      r.den_pos r.reduced (hrat.pow j) hε
  have ht : Tendsto (fun n : ℕ ↦ n / m) atTop atTop := le_of_eq (map_div_atTop_eq_nat m hm)
  filter_upwards [ht.eventually hu] with n hn z
  have h := hn (n % m) (Finset.mem_range.mpr (Nat.mod_lt _ hm)) z
  rw [← pow_mul, ← pow_add, Nat.mod_add_div] at h
  refine h.imp_right fun h' ↦ lt_of_le_of_lt (exp_le_exp.mpr ?_) h'
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.div_le_self _ _)) (neg_nonpos.mpr hε.le)

/-- The greedy term is no larger than the prime provided by the gap bound. -/
private theorem next_le {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (term k (n + 1) : ℝ) ≤
      (term k n : ℝ) ^ k + √((term k n : ℝ) ^ k) * log ((term k n : ℝ) ^ k) := by
  have hp : 2 ≤ (term k n : ℝ) := by exact_mod_cast (prime_term k n).two_le
  have h : 4 ≤ (term k n : ℝ) ^ k := by
    calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (term k n : ℝ) ^ 2 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  obtain ⟨q, hq, hl, hu⟩ := primeAbove h
  exact le_trans (Nat.cast_le.mpr (after_le (by exact_mod_cast hl) hq)) hu

/-- If `p ≤ y < p+1` and `k ≥ 3`, the extra factor `y-p` multiplies
at least `p^(k-1)` in `y^k - p^k`. Compare this with the square-root gap. -/
private theorem gap_to_error {k : ℕ} (hk : 3 ≤ k) {p y : ℝ}
    (hp : 2 ≤ p) (hy : p ≤ y) (hy' : y < p + 1)
    (hh : y ^ k ≤ p ^ k + √(p ^ k) * log (p ^ k) + 1) :
    (y - p) * √y ≤ 2 * (k * log y + 1) := by
  have hp₀ : 0 < p := by linarith
  have hy₀ := hp₀.trans_le hy
  have hpow : p ^ 3 ≤ p ^ k := pow_le_pow_right₀ (by linarith) hk
  have hs : 1 ≤ √(p ^ k) := Real.one_le_sqrt.mpr (one_le_pow₀ (by linarith))
  have hs' : p * √y ≤ 2 * √(p ^ k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hy₀.le, mul_pow, sq_sqrt (by positivity)]
    nlinarith only [hpow, mul_le_mul_of_nonneg_left (show y ≤ 4 * p by linarith) (sq_nonneg p)]
  have hbase : y * p ^ k ≤ p * y ^ k := by
    have h1 : k - 1 + 1 = k := by omega
    calc
      _ = y * (p ^ (k - 1) * p) := by rw [← pow_succ, h1]
      _ ≤ y * (y ^ (k - 1) * p) := by gcongr
      _ = _ := by rw [mul_comm (y ^ (k - 1)), ← mul_assoc, mul_comm y p,
        mul_assoc, ← pow_succ', h1]
  have hlog : log (p ^ k) ≤ (k : ℝ) * log y := by
    rw [log_pow]
    exact mul_le_mul_of_nonneg_left (log_le_log hp₀ hy) (by positivity)
  have H : (y - p) * √(p ^ k) ≤ p * (k * log y + 1) := by
    apply le_of_mul_le_mul_right _ (show 0 < √(p ^ k) by positivity)
    rw [mul_assoc, mul_self_sqrt (by positivity)]
    nlinarith only [hbase, mul_le_mul_of_nonneg_left hh hp₀.le,
      mul_le_mul_of_nonneg_left hlog (show 0 ≤ p * √(p ^ k) by positivity),
      mul_le_mul_of_nonneg_left hs hp₀.le]
  apply le_of_mul_le_mul_left _ hp₀
  linarith only [H, mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hy)]

/-- The fractional part is positive, even though the error is exponentially small. -/
theorem term_lt_power {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (term k n : ℝ) < constant k ^ (k ^ (n + 1)) := by
  have hk₀ : 0 < k := by omega
  have h := (lower_strictMono hk₀ (Nat.lt_succ_self n)).trans_le (lower_le_constant hk (n + 1))
  have h' := pow_lt_pow_left₀ h (root_nonneg k n (term k n)) (by positivity : k ^ (n + 1) ≠ 0)
  unfold lower at h'
  rwa [root_pow hk₀] at h'

/-- Applying the gap estimate one step ahead bounds the fractional part at this step. -/
private theorem error_bound {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    let y := constant k ^ (k ^ (n + 1))
    (y - term k n) * √y ≤ 2 * (k * log y + 1) := by
  have h : 0 < constant k := zero_lt_one.trans (one_lt_constant hk)
  have hu (i : ℕ) := ((Nat.floor_eq_iff (by positivity : 0 ≤ constant k ^ (k ^ (i + 1)))).mp
    (floor_constant hk i)).2
  apply gap_to_error hk (by exact_mod_cast (prime_term k n).two_le)
    (term_lt_power hk n).le (hu n)
  rw [← pow_mul, ← pow_succ]
  exact (hu (n + 1)).le.trans (add_le_add_left (next_le hk n) _)

/-- With `ε = log(a)/4`, an exponential of rate `ε` absorbs the linear factor in
the logarithm of `a^m`. -/
private theorem eventually_exp_bound {a : ℝ} (ha : 1 < a) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2 * (k * log (a ^ m) + 1) ≤ exp (-(log a / 4) * m) * √(a ^ m) := by
  have he : 0 < log a / 4 := div_pos (log_pos ha) (by norm_num)
  have ht : Tendsto (fun m : ℕ ↦ log a / 4 * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop he
  filter_upwards [ht.eventually (eventually_ge_atTop (32 * (k : ℝ) + 4))] with m hm
  let u := log a / 4 * m
  have hu : 32 * (k : ℝ) + 4 ≤ u := hm
  have hu₀ : 0 ≤ u := by positivity
  have hap := zero_lt_one.trans ha
  have hs : √(a ^ m) = exp (2 * u) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (by positivity), log_pow]
    congr 1
    unfold u
    ring
  rw [hs, neg_mul, ← exp_add, show -(log a / 4 * (m : ℝ)) + 2 * u = u by
    change -u + 2 * u = u
    ring]
  calc
    _ = 8 * (k : ℝ) * u + 2 := by rw [log_pow]; unfold u; ring
    _ ≤ (u / 2 + 1) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hu hu₀]
    _ ≤ exp (u / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_one_le_exp _) 2
    _ = exp u := by rw [sq, ← exp_add, add_halves]

/-- The greedy sequence gives exponentially close approximations along the
exponents `k^(n+1)`. The inequalities are strict on the prime side. -/
theorem eventually_error_le {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, constant k ^ (k ^ (n + 1)) - term k n ≤
      exp (-(log (constant k) / 4) * (k ^ (n + 1) : ℕ)) := by
  have ha := one_lt_constant hk
  have ha₀ := zero_lt_one.trans ha
  have ht : Tendsto (fun n : ℕ ↦ k ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < k by omega)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (eventually_exp_bound ha k)] with n hn
  exact le_of_mul_le_mul_right ((error_bound hk n).trans hn) (by positivity)

/-- **Every positive integer power of the least constant is irrational.** -/
theorem irrational_pow {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m) : Irrational (constant k ^ m) := by
  rintro ⟨r, hr⟩
  have ha := one_lt_constant hk
  have hε : 0 < log (constant k) / 4 := div_pos (log_pos ha) (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ k ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < k by omega)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, hclose, hfar⟩ :=
    ((eventually_error_le hk).and (ht.eventually (eventually_separated ha hε hm hr))).exists
  have h := hfar (term k n)
  rw [Int.cast_natCast, abs_of_pos (sub_pos.mpr (term_lt_power hk n))] at h
  exact (h.resolve_left (term_lt_power hk n).ne').not_ge hclose

/-- In particular each least constant, including Mills' constant, is irrational. -/
theorem irrational {k : ℕ} (hk : 3 ≤ k) : Irrational (constant k) := by
  simpa using irrational_pow hk (show 0 < 1 by decide)

/-- Mills' constant is irrational. -/
theorem mills_irrational : Irrational (constant 3) := irrational le_rfl

end Mills
