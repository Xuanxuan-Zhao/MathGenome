import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A4

namespace IndexGeometry.TOP05.EightGradingSpec
open RealSpec AntipodalSpec EightfoldSpec
universe u

def result : Prop :=
  ∀ P : Pointed.{u}, Good P → ∀ q : ℤ,
    ∃ a : graded (q - 8) P ≃+ reduced (smashSpace (suspended q P) D), Change a

end IndexGeometry.TOP05.EightGradingSpec
