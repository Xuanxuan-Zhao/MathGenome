import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.Cancellation.StepCompare
open HandleData SurgeryData Set Filter Topology
universe u

def alignRimType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A M P₁ P₂ : Closed.{u} d}
    {D : Cobordism A M} {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
    (_ : Collared D) (N : Framing M (k+1) q)
    (T₁ : Step D.outgoing E₁.outgoing N) (T₂ : Step D.outgoing E₂.outgoing N),
    T₁.glue.old ∘ D.incoming.map = E₁.incoming.map →
    T₂.glue.old ∘ D.incoming.map = E₂.incoming.map →
    let L := T₁.glue
    let R := T₂.glue
    let a := D.outgoing.map ∘ N.a
    ∃ (F : D.W.X ≃ₜ D.W.X) (G : Handle (k+1) q ≃ₜ Handle (k+1) q)
      (ρ : Wall (k+1) q ≃ Wall (k+1) q) (r : ℝ),
      0 < r ∧ r ≤ L.rounding.radius ∧ r ≤ R.rounding.radius ∧
      (∀ x, ⇑F =ᶠ[𝓝 (D.incoming.map x)] id) ∧
      (∀ x, matchesAt (charts D.W.smooth) (charts D.W.smooth) F x) ∧
      (∀ x, matchesAt (handlePlots (k+1) q) (handlePlots (k+1) q) G x) ∧
      (∀ z, F (a z) = a (ρ z)) ∧ (∀ z, G (wall z) = wall (ρ z)) ∧
      (∀ z (p : leftHalf L.rounding.radius) (b : leftHalf R.rounding.radius),
        p.val ∈ square r → p.val = b.val →
        F (L.rounding.left (z,p)) = R.rounding.left (z,b)) ∧
      (∀ z (p : quadrant L.rounding.radius) (b : quadrant R.rounding.radius),
        p.val ∈ square r → p.val = b.val →
        G (L.rounding.right (z,p)) = R.rounding.right (z,b))

end JointTopology.Cancellation.StepCompare
