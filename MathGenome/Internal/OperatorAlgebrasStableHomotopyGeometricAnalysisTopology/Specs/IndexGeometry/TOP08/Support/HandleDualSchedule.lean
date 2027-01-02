import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBlockGeometry

namespace IndexGeometry.TOP08.HandleBlockGeometry
open SmoothManifolds.CornerData
open scoped unitInterval

def dualScheduleSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d}
    {W : CornerManifold (d+1) X} {L U S c} (p : Sided W L U S c), SmoothSided p →
    ∃ r : Sided W U L S (dual d c),
      SmoothSided r ∧ DualMarks p r ∧
      ∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,unitInterval.symm t)

end IndexGeometry.TOP08.HandleBlockGeometry
