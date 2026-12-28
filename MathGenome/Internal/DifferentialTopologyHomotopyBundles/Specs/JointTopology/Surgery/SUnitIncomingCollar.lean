import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.Surgery.UnitIncoming
open HandleData SurgeryData SmoothManifolds ModelData Topology Set

def statement : Prop :=
  ∀ {L N M : Closed.{0} 2} {C : Cobordism L N} {a : Framing L 1 2}
    (T : Trace a C) (W : Cobordism L M) (i : C.W.X → W.W.X),
    IsEmbedding i → i ∘ C.incoming.map = W.incoming.map →
    (∃ U : Set C.W.X, IsOpen U ∧ range C.incoming.map ⊆ U ∧ IsOpen (i '' U) ∧
      ∀ x ∈ U, matchesAt (charts C.W.smooth) (charts W.W.smooth) i x ∧
        (i x ∈ boundary W.W.smooth ↔ x ∈ boundary C.W.smooth)) →
    ∃ (c : Collared W) (r δ : ℝ), 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < c.left.width ∧
      ∀ x (t : unitInterval) (h : Ico (0 : ℝ) c.left.width), t.val ≤ δ →
        h.val = r * t.val →
        i (T.step.glue.old (T.parametrization (x,t))) = c.left.j (x,h)

end JointTopology.Surgery.UnitIncoming
