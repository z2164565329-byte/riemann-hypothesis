module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Covolume comparison using two sets of translates

These are the parts of the one-sided bound comparison used with the sharper size,
index and covolume estimates. The Tau Ceti release pinned here predates the new bounds.
-/

@[expose] public section

open Real

namespace New.CovolumeComparison

/-- Cancelling the main term preserves a correction for the part of the target that the
family does not span. Here `U` and `L` are the upper and lower covolume errors per dimension,
`i` is the log-index bound, and `r` is the weighted remainder. No sign assumptions are needed. -/
theorem weightedRemainder_add_defect_le {n d H r U L c i : ℝ}
    (hc : c ≤ n * (H - r + U)) (hlower : d * (H - L) ≤ c + 2 * i) :
    n * r + (d - n) * (H + U) ≤ d * (U + L) + 2 * i := by
  linear_combination hc + hlower

/-- Compare upper and lower covolume estimates at any scale. If the span has relative
dimension at least `τ`, it suffices to cover the sum of the two errors and twice the
index per target dimension by `τ * R`. The weighted remainder need not be nonnegative. -/
theorem weightedRemainder_le_of_covolume_comparison {n d τ H r U L I c i R : ℝ}
    (hn : 0 < n) (hnd : n ≤ d) (hspan : τ * d ≤ n) (hH : 0 ≤ H + U) (hR : 0 ≤ R)
    (hc : c ≤ n * (H - r + U)) (hi : i ≤ d * I) (hlower : d * (H - L) ≤ c + 2 * i)
    (hbudget : U + L + 2 * I ≤ τ * R) :
    r ≤ R := by
  apply le_of_mul_le_mul_left _ hn
  have hdef := mul_nonneg (sub_nonneg.mpr hnd) hH
  have htotal := mul_le_mul_of_nonneg_left hbudget (hn.le.trans hnd)
  have hrank := mul_le_mul_of_nonneg_right hspan hR
  linear_combination weightedRemainder_add_defect_le hc hlower + hdef + 2 * hi + htotal + hrank

/-- The number of selected source dimensions is at most `15 log x` per target
dimension when the selection is made at scale `x`. -/
private theorem log_translate_le {x : ℝ} (hx : 3 ≤ x) :
    log (1 + 2 * x ^ 2) ≤ 3 * log x := by
  have h : 1 + 2 * x ^ 2 ≤ x ^ 3 := by
    nlinarith [sq_nonneg (x - 1), mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h

/-- The first selection pays for every source dimension, at most `15 log x` per
target dimension. The second pays the full price only at the level. Its other
costs are proportional to `k`, the number of vectors added in the second selection.
Here `A = f a`, `T = log x₁`, and `u`, `v` count selected source dimensions. -/
theorem index_le_of_two_selections {x b d A T m u v k : ℝ}
    (hx : 3 ≤ x) (hb : 3 ≤ b) (hd : 0 ≤ d) (hA : 0 ≤ A) (hT : 0 ≤ T) (hm : 0 ≤ m)
    (hu : u ≤ 5 * d * log (1 + 2 * x ^ 2)) (hv : v ≤ 5 * d * log (1 + 2 * b ^ 2))
    (hk : k ≤ 4 / x ^ 2 * d) (h₁ : log x * T ≤ log b) (h₂ : m * T ≤ x ^ 2 * log b) :
    u * (34 * A * T) + (v * (2 * A) + k * (17 * m * A * T)) ≤ d * (608 * A * log b) := by
  have hx₀ : 0 < x := by linarith
  have hu' : u * (34 * A * T) ≤ d * (510 * A * log b) := by
    calc
      _ ≤ 5 * d * (3 * log x) * (34 * A * T) := by
        grw [hu, log_translate_le hx]
      _ = d * (510 * A * (log x * T)) := by ring
      _ ≤ _ := by gcongr
  have hv' : v * (2 * A) ≤ d * (30 * A * log b) := by
    grw [hv, log_translate_le hb]
    exact le_of_eq (by ring)
  have hk' : k * (17 * m * A * T) ≤ d * (68 * A * log b) := by
    calc
      _ ≤ 4 / x ^ 2 * d * (17 * m * A * T) := by gcongr
      _ = 4 / x ^ 2 * d * (17 * A * (m * T)) := by ring
      _ ≤ 4 / x ^ 2 * d * (17 * A * (x ^ 2 * log b)) := by gcongr
      _ = _ := by field_simp; ring
  linear_combination hu' + hv' + hk'

/-- A short family of rank at least `(1 - 4 / b²) d` pays three error units for
size, five for the lower covolume, and at most a quarter unit for its index.
At `b ≥ 10` these costs and the missing dimensions fit into nine units. -/
theorem weightedRemainder_le_nine_mul {n d : ℕ} {b E H r c i : ℝ}
    (hb : 10 ≤ b) (hd : 0 < d) (hnd : n ≤ d)
    (hspan : (1 - 4 / b ^ 2) * (d : ℝ) ≤ n) (hE : 0 ≤ E) (hH : 0 ≤ H + 3 * E)
    (hc : c ≤ (n : ℝ) * (H - r + 3 * E)) (hi : i ≤ (d : ℝ) * (E / 4))
    (hlower : (d : ℝ) * (H - 5 * E) ≤ c + 2 * i) :
    r ≤ 9 * E := by
  have hfrac : (24 / 25 : ℝ) ≤ 1 - 4 / b ^ 2 := by
    have hb₀ : 0 < b := by linarith
    have h : 4 / b ^ 2 ≤ (1 / 25 : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hdim := (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg d)).trans hspan
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hdim
  exact weightedRemainder_le_of_covolume_comparison hn (by exact_mod_cast hnd) hdim hH
    (by positivity) hc hi hlower (by linarith)

end New.CovolumeComparison
