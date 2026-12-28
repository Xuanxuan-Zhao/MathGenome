import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.BallTube
open HandleData SurgeryData Set
universe u

def uniqueStepType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A M N L : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
    {a : Framing M 1 d} (S : Step D.outgoing E.outgoing a)
    (B : Step D.outgoing C.outgoing a),
    S.glue.old ∘ D.incoming.map = E.incoming.map →
    B.glue.old ∘ D.incoming.map = C.incoming.map →
    ∃ (F : E.W.X → C.W.X) (g : N.X → L.X),
      IsDiffeomorphism E.W.smooth C.W.smooth F ∧
      IsDiffeomorphism N.smooth L.smooth g ∧
      F ∘ E.outgoing.map = C.outgoing.map ∘ g ∧
      ∃ U : Set D.W.X, IsOpen U ∧ range D.incoming.map ⊆ U ∧
        EqOn (F ∘ S.glue.old) B.glue.old U

end JointTopology.BallTube
