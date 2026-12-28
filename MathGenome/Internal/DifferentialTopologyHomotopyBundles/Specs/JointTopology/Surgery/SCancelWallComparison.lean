import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.Cancellation.StepCompare
open HandleData SurgeryData Set Filter Topology
universe u

def compareAlignedType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A M P₁ P₂ : Closed.{u} d}
    {D : Cobordism A M} {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
    (_ : Collared D) (N : Framing M (k+1) q)
    (T₁ : Step D.outgoing E₁.outgoing N) (T₂ : Step D.outgoing E₂.outgoing N),
    T₁.glue.old ∘ D.incoming.map = E₁.incoming.map →
    T₂.glue.old ∘ D.incoming.map = E₂.incoming.map →
    (∃ (F : D.W.X ≃ₜ D.W.X) (G : Handle (k+1) q ≃ₜ Handle (k+1) q)
       (ρ : Wall (k+1) q ≃ Wall (k+1) q) (r : ℝ),
       0 < r ∧ r ≤ T₁.glue.rounding.radius ∧ r ≤ T₂.glue.rounding.radius ∧
       (∀ x, ⇑F =ᶠ[𝓝 (D.incoming.map x)] id) ∧
       (∀ x, matchesAt (charts D.W.smooth) (charts D.W.smooth) F x) ∧
       (∀ x, matchesAt (handlePlots (k+1) q) (handlePlots (k+1) q) G x) ∧
       (∀ z, F ((D.outgoing.map ∘ N.a) z) = (D.outgoing.map ∘ N.a) (ρ z)) ∧
       (∀ z, G (wall z) = wall (ρ z)) ∧
       (∀ z (p : leftHalf T₁.glue.rounding.radius) (b : leftHalf T₂.glue.rounding.radius),
         p.val ∈ square r → p.val = b.val →
         F (T₁.glue.rounding.left (z,p)) = T₂.glue.rounding.left (z,b)) ∧
       (∀ z (p : quadrant T₁.glue.rounding.radius) (b : quadrant T₂.glue.rounding.radius),
         p.val ∈ square r → p.val = b.val →
         G (T₁.glue.rounding.right (z,p)) = T₂.glue.rounding.right (z,b))) →
    ∃ K : E₁.W.X → E₂.W.X,
      IsDiffeomorphism E₁.W.smooth E₂.W.smooth K ∧
      K '' range E₁.outgoing.map = range E₂.outgoing.map ∧
      (∀ y, K y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) ∧
      ∀ x, K ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old

end JointTopology.Cancellation.StepCompare
