import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGluing

namespace IndexGeometry.TOP05.RealGluingSpec
universe u

def complexFormsType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X],
    ∀ V : PlaneBundle ℝ X, ∃ E, Nonempty (Form V E)

end IndexGeometry.TOP05.RealGluingSpec
