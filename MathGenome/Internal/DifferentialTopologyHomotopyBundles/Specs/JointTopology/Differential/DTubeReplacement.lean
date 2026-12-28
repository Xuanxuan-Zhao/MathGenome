import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.BallTube
open HandleData SurgeryData Set
universe u

def markedReplacementType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A L N : Closed.{u} d} {C : Cobordism A L}
    {D : Cobordism A N} {a : Framing N 1 d}
    (B : Attachment D.W C.W (D.outgoing.map ∘ a.a)),
    let R := B.rounding
    (∀ x, B.old x ∈ range C.outgoing.map ↔ ∃ v : complement a, D.outgoing.map v.val = x) →
    (∀ p, B.block p ∈ range C.outgoing.map ↔ p ∈ freeFace 1 d) →
    (∀ p : angle R.radius, (R.change p).val.1 - (R.change p).val.2 = p.val.1 - p.val.2 ∧
      (p.val.1+p.val.2 = -|p.val.1-p.val.2| ↔
        (R.change p).val.1+(R.change p).val.2 = R.graph (p.val.1-p.val.2))) →
    (∀ p : Rim 1 d × R.domain, R.chart p ∈ range C.outgoing.map ↔
      R.graph (p.2.val.1-p.2.val.2) = p.2.val.1+p.2.val.2) →
    ∃ E : Replacement a L,
      (∀ x, C.outgoing.map (E.keep x) = B.old (D.outgoing.map x.val)) ∧
      (∀ p, C.outgoing.map (E.insert p) = B.block (free p))

end JointTopology.BallTube
