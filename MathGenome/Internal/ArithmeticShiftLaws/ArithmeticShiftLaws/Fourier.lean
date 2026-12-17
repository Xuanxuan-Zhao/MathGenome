import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Fourier
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Fejer
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FiniteFourier

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.Fourier

open Specs.ComplexShiftLimits.Fejer
open scoped BigOperators

theorem circleHaarInTurns : Specs.ArithmeticShiftLaws.Fourier.circleHaarInTurns := by
  unfold Specs.ArithmeticShiftLaws.Fourier.circleHaarInTurns
  have hvolume : (volume : Measure UnitAddCircle) = circleHaar := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  rw [← hvolume]
  simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0

theorem fejerFormulaInTurns : Specs.ArithmeticShiftLaws.Fourier.fejerFormulaInTurns := by
  intro n x
  unfold kernelValue
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_natCast]

theorem fejerFormulaInRadians : Specs.ArithmeticShiftLaws.Fourier.fejerFormulaInRadians := by
  intro n θ
  rw [fejerFormulaInTurns]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp

theorem fejerNonnegative : Specs.ArithmeticShiftLaws.Fourier.fejerNonnegative :=
  ComplexShiftLimits.fejer_nonnegative

theorem fejerIntegralOne : Specs.ArithmeticShiftLaws.Fourier.fejerIntegralOne :=
  ComplexShiftLimits.fejer_integral_one

theorem fejerConcentration : Specs.ArithmeticShiftLaws.Fourier.fejerConcentration :=
  ComplexShiftLimits.fejer_concentration

theorem fejerProductIntegralOne : Specs.ArithmeticShiftLaws.Fourier.fejerProductIntegralOne := by
  intro ι _ n hn
  unfold productValue
  rw [integral_fintype_prod_eq_prod]
  simp [fejerIntegralOne n hn]

theorem fejerCircleApproximation : Specs.ArithmeticShiftLaws.Fourier.fejerCircleApproximation :=
  ComplexShiftLimits.fejer_circle_approximation

theorem fejerUniformConvergence : Specs.ArithmeticShiftLaws.Fourier.fejerUniformConvergence :=
  ComplexShiftLimits.fejer_uniform_convergence

theorem fejerConvolutionPolynomial : Specs.ArithmeticShiftLaws.Fourier.fejerConvolutionPolynomial :=
  ComplexShiftLimits.fejer_convolution_polynomial

theorem charactersInTurns : Specs.ArithmeticShiftLaws.Fourier.charactersInTurns := by
  intro ι _ a x
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, AddCircle.toCircle_zsmul,
    ShiftLimits.FiniteFourierSpec.monomial, ShiftLimits.MomentsSpec.circleMonomial, Circle.coe_zpow]

theorem finiteAddTorusApproximation : Specs.ArithmeticShiftLaws.Fourier.finiteAddTorusApproximation := by
  intro ι _ f ε hε
  have h := (Metric.tendstoUniformly_iff.mp (fejerUniformConvergence f)) ε hε
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨k, a, c, hp⟩ := fejerConvolutionPolynomial n f
  refine ⟨k, a, c, fun x => ?_⟩
  simpa only [hp x, dist_eq_norm, norm_sub_rev] using hn x

theorem finiteTorusApproximation : Specs.ArithmeticShiftLaws.Fourier.finiteTorusApproximation :=
  ComplexShiftLimits.FourierTests.finiteTorusApproximation

theorem cylinderUniformDensity : Specs.ArithmeticShiftLaws.Fourier.cylinderUniformDensity :=
  ComplexShiftLimits.FourierTests.cylinderUniformDensity

theorem cylinderL2Density : Specs.ArithmeticShiftLaws.Fourier.cylinderL2Density :=
  ComplexShiftLimits.FourierTests.cylinderL2Density

theorem finiteLawEqIffMoments : Specs.ArithmeticShiftLaws.Fourier.finiteLawEqIffMoments :=
  fun μ ν => ShiftLimits.finiteLaw_eq_iff_moments μ ν

theorem finiteLawWeakConvergesIffMoments :
    Specs.ArithmeticShiftLaws.Fourier.finiteLawWeakConvergesIffMoments :=
  fun L μs μ => ShiftLimits.finiteLaw_weakConverges_iff_moments L μs μ

theorem torusLawEqIffMoments : Specs.ArithmeticShiftLaws.Fourier.torusLawEqIffMoments :=
  ComplexShiftLimits.FourierTests.torusLaw_eq_iff_moments

theorem torusLawWeakConvergesIffMoments : Specs.ArithmeticShiftLaws.Fourier.torusLawWeakConvergesIffMoments :=
  ComplexShiftLimits.FourierTests.torusLaw_weakConverges_iff_moments

theorem continuousDetermines : Specs.ArithmeticShiftLaws.Fourier.continuousDetermines :=
  ComplexShiftLimits.CompactTests.continuousDetermines

end ArithmeticShiftLaws.Fourier
