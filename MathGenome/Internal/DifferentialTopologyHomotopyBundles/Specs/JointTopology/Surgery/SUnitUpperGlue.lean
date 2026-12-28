import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.SUnitUpperGlue
open HandleData SurgeryData Topology Set

/-- Attach the second handle after extending the intermediate end.
The composite inclusion retains the smooth incoming germ. -/
def statement : Prop :=
  ∀ {L N : Closed.{0} 2} (C : Cobordism L N), ConnectedSpace C.W.X →
    Collared C → ConnectedSpace N.X → ∀ b : Framing N 2 1,
    ∃ (E : Cobordism L N) (s : C.W.X → E.W.X),
      Nonempty (Extension C.outgoing E.outgoing s) ∧
      s ∘ C.incoming.map = E.incoming.map ∧
      ∃ (M : Closed.{0} 2) (W : Cobordism L M), ConnectedSpace W.W.X ∧
      ∃ H : Step E.outgoing W.outgoing b,
        H.glue.old ∘ E.incoming.map = W.incoming.map ∧
        let i := H.glue.old ∘ s
        IsEmbedding i ∧ ∃ U : Set C.W.X, IsOpen U ∧ range C.incoming.map ⊆ U ∧
          IsOpen (i '' U) ∧ ∀ x ∈ U,
            matchesAt (charts C.W.smooth) (charts W.W.smooth) i x ∧
            (i x ∈ boundary W.W.smooth ↔ x ∈ boundary C.W.smooth)

end JointTopology.SUnitUpperGlue
