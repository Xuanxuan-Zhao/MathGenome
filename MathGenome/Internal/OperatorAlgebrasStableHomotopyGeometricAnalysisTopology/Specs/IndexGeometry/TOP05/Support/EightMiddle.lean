import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A4

namespace IndexGeometry.TOP05.EightMiddleSpec
open RealSpec RealGluingSpec AntipodalSpec EightfoldSpec
universe u

def result : Prop :=
  ∃ c : reduced D, ∀ X : Pointed.{u}, Good X →
    ∃ e, Product c (smashSpace X A) e

end IndexGeometry.TOP05.EightMiddleSpec
