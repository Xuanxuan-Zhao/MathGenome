import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.BallTube
open HandleData SurgeryData Set Topology
open scoped ContDiff
universe u

def capEndType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A L N : Closed.{u} d} {C : Cobordism A L}
    {D : Cobordism A N} {z : Framing L 0 (d+1)}
    (Z : Step C.outgoing D.outgoing z),
    Z.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ →
    let Q := {p : V d × ℝ // ‖p.1‖^2 ≤ 1/4 - φ (p.2-1/4)}
    ∀ j : Q → D.W.X, IsEmbedding j → range j = range Z.glue.block →
    (∀ x, Z.glue.old x ∈ range D.outgoing.map ↔ x ∈ range C.outgoing.map) ∧
    (∀ p : Q, j p ∈ range D.outgoing.map ↔ ‖p.val.1‖^2 = 1/4 - φ (p.val.2-1/4))

end JointTopology.BallTube
