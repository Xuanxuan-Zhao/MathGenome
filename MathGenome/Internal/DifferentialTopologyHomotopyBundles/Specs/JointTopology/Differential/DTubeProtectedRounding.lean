import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeSignedSmooth

namespace JointTopology.BallTube
open HandleData SurgeryData Set Topology
universe u

def roundProtectedType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A M N L : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
    {a b : Framing M 1 d}, Disjoint (range a.a) (range b.a) →
    ∀ (S : Step D.outgoing E.outgoing a) (T : Step D.outgoing C.outgoing a),
    S.glue.old ∘ D.incoming.map = E.incoming.map →
    T.glue.old ∘ D.incoming.map = C.incoming.map →
    ∀ (F : E.W.X ≃ₜ C.W.X) (t : ℝ) (U : Set D.W.X),
    (0 < t ∧ t ≤ min S.glue.rounding.radius T.glue.rounding.radius ∧
      Sharp.Aligned S.glue.rounding T.glue.rounding F t ∧
      (∀ y, matchesAt (Sharp.tests S.glue.rounding id) (Sharp.tests T.glue.rounding id) F y) ∧
      IsOpen U ∧ range D.incoming.map ∪ range (D.outgoing.map ∘ b.a) ⊆ U ∧
      EqOn (F ∘ S.glue.old) T.glue.old U) →
    ∃ (f : E.W.X → C.W.X) (O : Set D.W.X),
      IsDiffeomorphism E.W.smooth C.W.smooth f ∧
      IsOpen O ∧ range D.incoming.map ⊆ O ∧ EqOn (f ∘ S.glue.old) T.glue.old O ∧
      ∀ p, f (S.glue.old (D.outgoing.map (b.a p))) = T.glue.old (D.outgoing.map (b.a p))

end JointTopology.BallTube
