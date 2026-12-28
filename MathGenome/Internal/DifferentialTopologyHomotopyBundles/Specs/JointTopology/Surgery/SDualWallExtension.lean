import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.RelativeTrace
open HandleData SurgeryData
universe u

def wallExtensionType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
    {C D : Cobordism L M} (T : Trace a C) (U : Trace a D),
    T.step.endMap.keep = U.step.endMap.keep →
    T.step.endMap.insert = U.step.endMap.insert →
    (k = 0 ∨ q = 0 ∨
      ∀ e : C.W.X ≃ₜ D.W.X,
        (∀ p, e (T.step.glue.old (T.parametrization p)) =
          U.step.glue.old (U.parametrization p)) →
        (∀ z, e (T.step.glue.block z) = U.step.glue.block z) →
        ∃ O : Set C.W.X, IsOpen O ∧
          closure T.step.glue.rounding.zone ∪ (e ⁻¹' closure U.step.glue.rounding.zone) ⊆ O ∧
          ∀ x ∈ O, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x) →
    ∃ h : C.W.X ≃ₜ D.W.X,
      (∀ x, matchesAt (charts C.W.smooth) (charts D.W.smooth) h x) ∧
      (∀ x, h (C.incoming.map x) = D.incoming.map x) ∧
      (∀ y, h (C.outgoing.map y) = D.outgoing.map y)

end JointTopology.RelativeTrace
