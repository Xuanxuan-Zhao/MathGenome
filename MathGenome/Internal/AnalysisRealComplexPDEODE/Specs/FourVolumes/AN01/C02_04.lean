import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realGeometricSeries : Prop :=
  ∀ q : ℝ, |q| < 1 →
    RealSeriesHasSum (fun n => q ^ n) (1 - q)⁻¹ ∧
    RealSeriesAbsolutelyConverges (fun n => q ^ n)

def realGeometricDivergence : Prop :=
  ∀ q : ℝ, 1 ≤ |q| → ¬ RealSeriesConverges (fun n => q ^ n)

def complexGeometricSeries : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 →
    ComplexSeriesHasSum (fun n => q ^ n) (1 - q)⁻¹ ∧
    ComplexSeriesAbsolutelyConverges (fun n => q ^ n)

def complexGeometricDivergence : Prop :=
  ∀ q : ℂ, 1 ≤ ‖q‖ → ¬ ComplexSeriesConverges (fun n => q ^ n)

end Specs.FourVolumes.AN01
