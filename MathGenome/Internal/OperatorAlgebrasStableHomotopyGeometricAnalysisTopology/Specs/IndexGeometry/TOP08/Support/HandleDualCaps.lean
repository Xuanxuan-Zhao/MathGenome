import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleDualReduction

namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set SmoothManifolds.CornerData

def Sided.reflect_capsSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c), SmoothSided p →
    ∀ i : Fin (d+2), 0 < i.val → 0 < c i.val → d+1-i.val = 0 → (p.trace i).Reflected

end IndexGeometry.TOP08.HandleBlockGeometry
