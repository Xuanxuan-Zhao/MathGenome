import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CantorPath
import MathGenome.Internal.RealAnalysis.D11.Ch12.SingularContinuousCounterexample

open Set MeasureTheory

namespace FourVolumes.AN01

/-- The ternary Cantor staircase shared by the BV and ODE examples. -/
noncomputable def cantorPath : ℝ → ℝ := D11.Ch03.CantorFunction.Gamma

theorem cantorPath_properties :
    ContinuousOn cantorPath (Icc 0 1) ∧ Monotone cantorPath ∧
    MapsTo cantorPath (Icc 0 1) (Icc 0 1) ∧ cantorPath 0 = 0 ∧ cantorPath 1 = 1 :=
  D11.Ch12.SingularContinuousCounterexample.function_properties

theorem cantorPath_derivative_zero :
    ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt cantorPath 0 x :=
  D11.Ch12.SingularContinuousCounterexample.derivative_zero

end FourVolumes.AN01
