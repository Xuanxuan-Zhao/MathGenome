import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesSplitting

open CategoryTheory JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPositiveSpec
open JamesSplittingSpec TriangleSpec

def result : Prop :=
  ∀ [a : Preadditive CatSp] (p : ℕ), p.Prime → ∀ i : ℕ, 0 < i → ∀ E : Spc,
    Local p (L.obj E) →
    FromSpace p (power (p*i) 1) (susp (i*(p*2-2)) E) →
    ConnectivitySpec.lower E 0 ∧
      ∃ A : CatSp, CompactSpec.Cell A ∧ LocalizationAt p A (L.obj E)

end IndexGeometry.TOP05.JamesPositiveSpec
