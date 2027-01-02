import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGluing

namespace IndexGeometry.TOP05.RealGluingSpec
open RealSpec
universe u

def realFormsType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X],
    ∀ E : RealBundle (fixed X), ∃ V, Nonempty (Form V E)

end IndexGeometry.TOP05.RealGluingSpec
