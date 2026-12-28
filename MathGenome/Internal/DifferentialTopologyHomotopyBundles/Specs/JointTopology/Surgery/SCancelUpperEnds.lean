import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.Cancellation
open HandleData SurgeryData Set
universe u

structure MarkedAttachment {d k q : ℕ} [NeZero k] [NeZero q] {A M P : Closed.{u} d}
    (D : Cobordism A M) (E : Cobordism A P) (N : Framing M (k+1) q) where
  glue : Attachment D.W E.W (D.outgoing.map ∘ N.a)
  cover : range E.outgoing.map =
    range (fun x : complement N => glue.old (D.outgoing.map x.val)) ∪
    range (fun y : Wall q (k+1) => glue.block (free y))
  axes : ∀ p : angle glue.rounding.radius,
    let t := p.val.1 - p.val.2
    let b := (glue.rounding.change p).val
    b.1 - b.2 = t ∧ (b.1 + b.2 = glue.rounding.graph t ↔ p.val.1 + p.val.2 = -|t|)
  graph : ∀ w : Rim (k+1) q × glue.rounding.domain,
    glue.rounding.chart w ∈ range E.outgoing.map ↔
      w.2.val.1 + w.2.val.2 = glue.rounding.graph (w.2.val.1 - w.2.val.2)

def completeStepType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A M P : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A P} {N : Framing M (k+1) q}
    (B : MarkedAttachment D E N), ∃ T : Step D.outgoing E.outgoing N, T.glue = B.glue

end JointTopology.Cancellation
