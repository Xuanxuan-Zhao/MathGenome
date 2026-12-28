import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperBody
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperEnds

namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData Set Filter Topology
universe u

def installAttachmentType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (_ : Collared C) (S : Step C.outgoing D.outgoing a),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ (p : Prepared S.endMap N) (m : SignedModel S p)
      (P : Closed.{u} d) (E : Cobordism A P) (I : Enlarged m E),
      ∃ B : MarkedAttachment D E N, ∀ x, I.j =ᶠ[𝓝 (D.incoming.map x)] B.glue.old

end JointTopology.Cancellation.SignedModel
