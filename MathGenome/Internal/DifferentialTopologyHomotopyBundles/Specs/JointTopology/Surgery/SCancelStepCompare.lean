import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.Cancellation.StepCompare
open HandleData SurgeryData Set Filter Topology
universe u

/-- Relative uniqueness of the second attachment, with the same framed foot.
The two identifications of the old piece need agree only near the incoming end. -/
def compareType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A M P₁ P₂ : Closed.{u} d}
    {D : Cobordism A M} {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
    (_ : Collared D) (N : Framing M (k+1) q)
    (T₁ : Step D.outgoing E₁.outgoing N) (T₂ : Step D.outgoing E₂.outgoing N),
    T₁.glue.old ∘ D.incoming.map = E₁.incoming.map →
    T₂.glue.old ∘ D.incoming.map = E₂.incoming.map →
    ∃ K : E₁.W.X → E₂.W.X,
      IsDiffeomorphism E₁.W.smooth E₂.W.smooth K ∧
      K '' range E₁.outgoing.map = range E₂.outgoing.map ∧
      (∀ y, K y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) ∧
      ∀ x, K ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old

end JointTopology.Cancellation.StepCompare
