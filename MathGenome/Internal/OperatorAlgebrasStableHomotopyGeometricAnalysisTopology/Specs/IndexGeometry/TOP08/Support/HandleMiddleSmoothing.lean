import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleBlocks

namespace IndexGeometry.TOP08.HandleBlockGeometry
open SmoothManifolds.CornerData Set

def Sided.middle_rounded_sweepsSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c), SmoothSided p →
    ∀ i : Fin (d+2), 0 < i.val → 0 < c i.val → 0 < d+1-i.val →
      ∃ C : AttachmentCharts (p.trace i), ∀ E : (p.trace i).Enlargement,
        (∀ j, E.footprint j ⊆ C.tube j) → Trace.Middle.RoundedSweeps C E

end IndexGeometry.TOP08.HandleBlockGeometry
