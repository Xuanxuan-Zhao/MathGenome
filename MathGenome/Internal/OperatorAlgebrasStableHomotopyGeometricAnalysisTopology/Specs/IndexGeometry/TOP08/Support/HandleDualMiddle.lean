import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleDualReduction

namespace IndexGeometry.TOP08.HandleBlockGeometry
open SmoothManifolds.CornerData Set

def Sided.reflect_middleSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c), SmoothSided p →
    ∀ i : Fin (d+2), 0 < i.val → 0 < c i.val → 0 < d+1-i.val →
      (p.trace i).Reflected

end IndexGeometry.TOP08.HandleBlockGeometry
