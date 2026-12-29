import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realGeometricSquareCoeff : Prop :=
  ∀ (r : ℝ) (n : ℕ),
    realCauchyProduct (fun j => r ^ j) (fun k => r ^ k) n =
      ((n : ℝ) + 1) * r ^ n

def realGeometricSquare : Prop :=
  ∀ r : ℝ, |r| < 1 →
    RealSeriesHasSum (fun n => ((n : ℝ) + 1) * r ^ n) ((1 - r) ^ 2)⁻¹ ∧
    RealSeriesAbsolutelyConverges (fun n => ((n : ℝ) + 1) * r ^ n)

end Specs.FourVolumes.AN01
