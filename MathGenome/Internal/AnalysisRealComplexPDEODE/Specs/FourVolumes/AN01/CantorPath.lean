import MathGenome.Internal.RealAnalysis.Specs.D11.Ch03.CantorFunction
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

abbrev cantorPathType := ℝ → ℝ

noncomputable def cantorPath : cantorPathType :=
  Specs.D11.Ch03.CantorFunction.Gamma_value

def cantorPath_properties : Prop :=
  ContinuousOn cantorPath (Icc 0 1) ∧ Monotone cantorPath ∧
  MapsTo cantorPath (Icc 0 1) (Icc 0 1) ∧ cantorPath 0 = 0 ∧ cantorPath 1 = 1

def cantorPath_derivative_zero : Prop :=
  ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt cantorPath 0 x

end Specs.FourVolumes.AN01
