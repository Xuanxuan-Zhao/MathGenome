import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RealCharacter
import MathGenome.Internal.ShiftLimits.ShiftLimits.Classical.Negative
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

open scoped LSeries.notation

namespace ComplexShiftLimits.RealCharacter

noncomputable section

abbrev coefficient := @RealCharacterSpec.coefficient
abbrev eulerFactor := @RealCharacterSpec.eulerFactor

theorem coefficientBound : RealCharacterSpec.coefficientBoundStatement := by
  classical
  intro q _ χ hreal n hn
  constructor
  · simp [RealCharacterSpec.coefficient, Complex.im_sum, hreal]
  · simpa [OrdinaryV89.PositiveConvolutionSpec.divisorSum, RealCharacterSpec.coefficient, Complex.re_sum,
      OrdinaryV89.characterSequence, LocalUniformity.characterSequence] using
      (ShiftLimits.Classical.divisorSumBound χ hreal n hn)

private theorem convolution_eq_coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (1 : ℕ → ℂ) ⍟ (fun n : ℕ => χ (n : ZMod q)) = coefficient χ := by
  funext n
  simp only [LSeries.convolution_def, Pi.one_apply, one_mul, RealCharacterSpec.coefficient]
  rw [← Nat.map_div_left_divisors, Finset.sum_map]
  rfl

theorem productSeries : RealCharacterSpec.productSeriesStatement := by
  intro q _ χ s hs
  have hz := (LSeries.one_convolution_eq_zeta_convolution (↗χ))
  have hsum := (ArithmeticFunction.LSeriesHasSum_zeta hs).convolution
    (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  rw [← hz, convolution_eq_coefficient χ, ← χ.LFunction_eq_LSeries hs] at hsum
  have hterm : (fun n : ℕ => coefficient χ n / (n : ℂ) ^ s) =
      LSeries.term (coefficient χ) s := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [RealCharacterSpec.coefficient]
    · exact (LSeries.term_of_ne_zero hn _ _).symm
  rw [hterm]
  exact hsum

theorem eulerProduct : RealCharacterSpec.eulerProductStatement := by
  intro q _ χ s hs
  rw [χ.LFunction_eq_LSeries hs]
  exact (riemannZeta_eulerProduct_hasProd hs).mul (χ.LSeries_eulerProduct_hasProd hs)

theorem eulerFactorValues : RealCharacterSpec.eulerFactorValuesStatement := by
  intro q χ s p
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [RealCharacterSpec.eulerFactor, h, ← mul_inv, show -(2 * s) = -s + -s by ring,
      Complex.cpow_add _ _ hp]
    congr 1
    ring
  · intro h
    simp [RealCharacterSpec.eulerFactor, h]
  · intro h
    simp [RealCharacterSpec.eulerFactor, h, pow_two]

theorem primeReciprocalDiverges : RealCharacterSpec.primeReciprocalDivergesStatement := by
  intro q _ χ hreal hnonprincipal
  exact ShiftLimits.Classical.primeReciprocalDiverges χ hreal hnonprincipal

end
end ComplexShiftLimits.RealCharacter
