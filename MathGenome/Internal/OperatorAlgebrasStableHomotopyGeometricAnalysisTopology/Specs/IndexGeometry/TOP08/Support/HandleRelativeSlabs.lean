import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMeshGluing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set JointTopology HandleData

def relativeSlabsSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {d : ℕ}
    {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ},
    Describes (tests A) A → ∀ (D : Schedule A L U S c), SmoothSchedule D →
    ∀ T : Fin (d+2) → Piece X, (∀ i, TraceMesh A S (D.trace i) (T i)) →
    ∃ (B : Piece X) (R : Fin (d+2) → Piece X),
      StripMesh A S D.initial B ∧
      (∀ i, StripMesh A S (D.after i) (R i)) ∧
      CutMatch B (T 0) D.initial.top ∧
      (∀ i : Fin (d+1), CutMatch (R i.castSucc) (T i.succ) (D.after i.castSucc).top) ∧
      ∀ i, CutMatch (T i) (R i) (D.trace i).high

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
