import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Fejer
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CompactTests

open Filter MeasureTheory
open scoped Topology

namespace Specs.ArithmeticShiftLaws.Fourier

open Specs.ComplexShiftLimits.Fejer

universe u v

/-- The period-one quotient carries normalized Lebesgue measure in turns. -/
def circleHaarInTurns : Prop :=
  MeasurePreserving ((↑) : ℝ → UnitAddCircle)
    (volume.restrict (Set.Ioc 0 1)) circleHaar

def fejerFormulaInTurns : Prop :=
  ∀ (n : ℕ) (x : ℝ),
    kernelValue n (x : UnitAddCircle) =
      (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (x : ℂ))‖ ^ 2

def fejerFormulaInRadians : Prop :=
  ∀ (n : ℕ) (θ : ℝ),
    kernelValue n ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n,
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ^ 2

def fejerNonnegative : Prop := Specs.ComplexShiftLimits.Fejer.nonnegative
def fejerIntegralOne : Prop := integralOne
def fejerConcentration : Prop := concentration

def fejerProductIntegralOne : Prop :=
  ∀ {ι : Type u} [Fintype ι] (n : ℕ), 0 < n →
    ∫ y, productValue n y ∂torusHaar ι = 1

def fejerCircleApproximation : Prop := circleApproximation

def fejerUniformConvergence : Prop := uniformConvergence.{u}
def fejerConvolutionPolynomial : Prop := convolutionPolynomial.{u}

/-- The Fourier characters in turns are the signed powers of the corresponding unit complex coordinates. -/
def charactersInTurns : Prop :=
  ∀ {ι : Type u} [Fintype ι] (a : ι → ℤ) (x : UnitAddTorus ι),
    UnitAddTorus.mFourier a x =
      ShiftLimits.FiniteFourierSpec.monomial a (fun i => AddCircle.toCircle (x i))

def finiteAddTorusApproximation : Prop :=
  ∀ {ι : Type u} [Fintype ι] (f : C(UnitAddTorus ι, ℂ)) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (a : Fin k → ι → ℤ) (c : Fin k → ℂ),
      ∀ x, ‖f x - ∑ j, c j * UnitAddTorus.mFourier (a j) x‖ < ε

def finiteTorusApproximation : Prop :=
  ComplexShiftLimits.FourierTestsSpec.finiteTorusApproximation.{u}

def cylinderUniformDensity : Prop :=
  ComplexShiftLimits.FourierTestsSpec.cylinderUniformDensity.{u}

def cylinderL2Density : Prop :=
  ComplexShiftLimits.FourierTestsSpec.cylinderL2Density.{u}

def finiteLawEqIffMoments : Prop := ShiftLimits.FiniteFourierSpec.uniquenessStatement.{u}

def finiteLawWeakConvergesIffMoments : Prop :=
  ShiftLimits.FiniteFourierSpec.convergenceStatement.{u, v}

def torusLawEqIffMoments : Prop := ComplexShiftLimits.FourierTestsSpec.torusLaw_eq_iff_moments.{u}

def torusLawWeakConvergesIffMoments : Prop :=
  ComplexShiftLimits.FourierTestsSpec.torusLaw_weakConverges_iff_moments.{u}

def continuousDetermines : Prop := ComplexShiftLimits.CompactTestsSpec.continuousDetermines.{u}

end Specs.ArithmeticShiftLaws.Fourier
