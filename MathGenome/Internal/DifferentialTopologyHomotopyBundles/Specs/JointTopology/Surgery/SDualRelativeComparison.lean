import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.RelativeTrace
open HandleData SurgeryData
universe u

def comparisonType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
    {E C : Cobordism L M} (V : Trace a E) (T : Trace a C),
    V.step.endMap.keep = T.step.endMap.keep →
    V.step.endMap.insert = T.step.endMap.insert →
    ∃ e : E.W.X ≃ₜ C.W.X,
      (∀ x, matchesAt (charts E.W.smooth) (charts C.W.smooth) e x) ∧
      (∀ x, e (E.incoming.map x) = C.incoming.map x) ∧
      (∀ y, e (E.outgoing.map y) = C.outgoing.map y)

end JointTopology.RelativeTrace
