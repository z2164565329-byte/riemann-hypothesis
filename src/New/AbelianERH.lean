-- The Dirichlet GRH proof in Main is Levent Alpöge's, with Claude.
module

public import Main
public import New.AbelianReduction

/-!
# Dedekind ERH for all abelian number fields

Apply the Dirichlet zero-free half-plane theorem in Main to the characters of an abelian
extension of the rationals. Kronecker–Weber supplies a cyclotomic embedding. The reduction
uses primitive L-functions, including the local factors at primes dividing the chosen level.

This argument makes no assertion about arbitrary nonabelian number fields.
-/

public section

open DirichletCharacter TauCeti TauCeti.LFunctions

/-- Express the half-plane theorem from Main in the Dirichlet GRH formulation. -/
theorem dirichletGRH_all : TauCeti.GRH := by
  rw [grh_def]
  intro n hn χ
  rw [dirichletGRH_iff_LFunction_ne_zero]
  exact LFunction_ne_zero_of_half_lt_re n χ

/-- The extended Riemann hypothesis for the Dedekind zeta function of any finite
abelian extension of the rationals. -/
theorem abelianDedekindERH (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    TauCeti.DedekindERH K :=
  dirichletGRH_all.dedekindERH_of_isAbelianGalois K

/-- Every zero in the open critical strip of such a field lies on its central line. -/
theorem abelianDedekindZetaC_eq_zero_re (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) (hz : dedekindZetaC K s = 0) :
    s.re = 1 / 2 :=
  (dedekindERH_iff_mem_Ioo K).mp (abelianDedekindERH K) s ⟨hs, hs'⟩ hz

/-- The zero-free half-plane formulation, excluding the pole by order. -/
theorem abelianExtendedRiemannHypothesis (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] : NumberField.ExtendedRiemannHypothesis K :=
  (dedekindERH_iff_extendedRiemannHypothesis K).mp (abelianDedekindERH K)

/-- The corresponding hypothesis for the completed Dedekind L-function data. -/
theorem abelianCompletedDedekindGRH (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] : (dedekindZetaData K).GeneralizedRiemannHypothesis :=
  (dedekindZetaData_generalizedRiemannHypothesis_iff K).mpr (abelianExtendedRiemannHypothesis K)
