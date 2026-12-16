import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.EulerSeries
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticEulerLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPeriodic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTrivial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTruncation
import Batteries.Tactic.OpenPrivate

open private quotient_character_values evaluate evaluate_summable evaluate_mul evaluate_one
  coeff_norm_mul character_finite euler_factor_finite coeff_norm_finset_prod evaluate_prod
  evaluate_eulerFactor_eq rationalFactor parameter mobius_terms_summable
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealInverse

open private summable_majorant norm_taylorTerm_mul_pow taylorTerm centerTerm
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticEulerLog

open private coefficient_tsum principal_term
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTrivial

namespace ShiftLimits.Analytic.EulerSeries

open OrdinaryV89
open SexticSeriesSpec (characterSeries)
open SexticInverseSeriesSpec (correctionSeries excludedPrimes mobiusSeries eulerFactor)
open scoped BigOperators

theorem coefficientEstimate : Spec.CoefficientEstimate :=
  SexticPeriodic.periodicCoefficientEstimate

theorem diskIdentity : Spec.DiskIdentity :=
  SexticEulerLog.diskIdentity

theorem centerBound : Spec.CenterBound := by
  intro q _ η v
  obtain ⟨hnz, hbound⟩ := SexticEulerLog.centerBound η v
  refine ⟨hnz, ?_⟩
  have hz : riemannZeta 2 = Complex.ofReal (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (2 : ℂ).re),
      Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast]
    rw [show (2 : ℂ) = (2 : ℕ) by norm_num, Complex.cpow_natCast]
  rw [hz, Complex.ofReal_re]
  exact hbound

theorem characterAbsoluteConvergence : Spec.CharacterAbsoluteConvergence := by
  intro q _ η v z hz
  refine (summable_majorant (norm_nonneg z) hz).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun ⟨n, k⟩ => ?_)
  have he :
      η ((n + 1 : ℕ) : ZMod q) * LocalUniformity.archimedeanTwist v (n + 1) *
          (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) ^ k / ((n + 1 : ℕ) : ℂ) ^ 2 /
          (k.factorial : ℂ) =
        taylorTerm (characterSequence η) v (n + 1) k := by
    unfold taylorTerm centerTerm characterSequence LocalUniformity.characterSequence
    ring
  dsimp only
  rw [he]
  exact norm_taylorTerm_mul_pow (characterSequence η) v z n k (η.norm_le_one _)

theorem primePowerAbsoluteConvergence : Spec.PrimePowerAbsoluteConvergence :=
  ⟨summable_sexticCoefficientTerm, summable_sexticCoefficientTerms_power⟩

theorem formalCoefficients : Spec.FormalCoefficients :=
  SexticEulerLog.formalCoefficients

theorem sexticCoefficient_vonMangoldt : Spec.VonMangoldtSeries :=
  OrdinaryV89.sexticCoefficient_vonMangoldt

theorem principalMajorant : Spec.PrincipalMajorant := by
  refine ⟨?_, norm_sexticCoefficient_le_principal, sexticCoefficient_principal_bound⟩
  intro m hm
  rw [coefficient_tsum _ _ _ hm]
  simp only [principal_term, ← Complex.ofReal_tsum, Complex.ofReal_re]

theorem twistValues : Spec.TwistValues := by
  intro q _ ψ n
  let : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  exact quotient_character_values ψ n

private theorem twistSeries_eq {q : ℕ} [NeZero q] [NeZero (q.lcm 3)]
    [NeZero (q * 3)] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    characterSeries (ψ.mul epsilonThree) v =
      characterSeries (SexticPeriodicSpec.epsilonTwist ψ) v := by
  ext k
  simp only [characterSeries, PowerSeries.coeff_mk]
  congr 1
  apply tsum_congr
  intro n
  rw [twistValues ψ, SexticPeriodic.epsilonTwistApply]

theorem nonexceptionalNorm : Spec.NonexceptionalNorm := by
  obtain ⟨K, hK, hnorm⟩ := SexticPeriodic.nonexceptionalCoeffNorm
  refine ⟨K, hK, ?_⟩
  intro q _ ψ v hp hex
  let : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  rw [twistSeries_eq]
  exact hnorm ψ v hp hex

theorem correctionNorm : Spec.CorrectionNorm :=
  SexticTruncation.correctionNorm

theorem mobiusAbsoluteConvergence : Spec.MobiusAbsoluteConvergence := by
  intro q _ ψ v r hr hr₁
  exact mobius_terms_summable ψ v hr hr₁

theorem mobiusBound : Spec.MobiusBound :=
  SexticIdealInverse.uniform_coefficient_bound

theorem formalInverse : Spec.FormalInverse :=
  SexticIdealInverse.inverse_identity

theorem diskInverse : Spec.DiskInverse := by
  intro q _ ψ v z hz
  let r : ℝ := (1 + ‖z‖) / 2
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ ≤ r := by dsimp [r]; linarith
  obtain ⟨hA, hC, hU⟩ := SexticIdealInverse.absolute_convergence ψ v r hr hr₁
  refine ⟨evaluate_summable hA hzr, evaluate_summable hC hzr, evaluate_summable hU hzr, ?_⟩
  change evaluate (characterSeries ψ v) z * evaluate (correctionSeries ψ v) z *
    evaluate (mobiusSeries ψ v) z = 1
  rw [← evaluate_mul hA hC hzr, ← evaluate_mul (coeff_norm_mul hA hC) hU hzr,
    formalInverse ψ v, evaluate_one]

theorem correctionValue : Spec.CorrectionValue := by
  intro q _ ψ v z hz
  let : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  let η := ψ.mul epsilonThree
  let F (p : ℕ) := eulerFactor ψ v p * eulerFactor η v p
  let r : ℝ := (1 + ‖z‖) / 2
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ ≤ r := by dsimp [r]; linarith
  have hF p := coeff_norm_mul (euler_factor_finite ψ v p hr) (euler_factor_finite η v p hr)
  change evaluate (characterSeries η v * ∏ p ∈ excludedPrimes ψ, F p) z =
    evaluate (characterSeries η v) z *
      ∏ p ∈ excludedPrimes ψ, rationalFactor ψ (parameter v z) p *
        rationalFactor η (parameter v z) p
  rw [evaluate_mul (character_finite η v hr hr₁)
    (coeff_norm_finset_prod hr _ F (fun p _ => hF p)) hzr,
    evaluate_prod hr _ F (fun p _ => hF p) hzr]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hpos : 0 < p := ((SexticInverseSeries.mem_excludedPrimes ψ).mp hp).1.pos
  rw [show F p = eulerFactor ψ v p * eulerFactor η v p from rfl,
    evaluate_mul (euler_factor_finite ψ v p hr) (euler_factor_finite η v p hr) hzr,
    evaluate_eulerFactor_eq ψ v hpos z, evaluate_eulerFactor_eq η v hpos z]

end ShiftLimits.Analytic.EulerSeries
