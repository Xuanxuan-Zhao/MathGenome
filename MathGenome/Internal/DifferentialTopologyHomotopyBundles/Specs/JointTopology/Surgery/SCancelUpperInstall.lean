import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelSignedModel

namespace JointTopology.Cancellation
open HandleData SurgeryData FlowCollar Set Filter Topology
universe u

def installType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (_ : Collared C) (S : Step C.outgoing D.outgoing a),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ p : Prepared S.endMap N,
    ∃ (m : SignedModel S p) (Q : Closed.{u} d) (E₀ : Cobordism A Q)
      (T₀ : Step D.outgoing E₀.outgoing N),
      T₀.glue.old ∘ D.incoming.map = E₀.incoming.map ∧
      ∃ R₂ : Realization m.S₀ m.D₂ m.h L C.W E₀.W,
        (∀ x, R₂.lower.put (R₂.ground.i x) = C.outgoing.map x) ∧
        R₂.upper.put '' (CollarExit.added m.D₂ m.h ∩ frontier m.D₂) =
          range E₀.outgoing.map ∧
        ∀ x, R₂.old =ᶠ[𝓝 (C.incoming.map x)] T₀.glue.old ∘ S.glue.old

end JointTopology.Cancellation
