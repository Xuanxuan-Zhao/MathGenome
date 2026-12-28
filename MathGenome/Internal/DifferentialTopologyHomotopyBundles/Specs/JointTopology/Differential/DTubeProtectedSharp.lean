import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeSignedSmooth

namespace JointTopology.BallTube
open HandleData SurgeryData Set Topology
universe u

def protectedSharpType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A M N L : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
    {a b : Framing M 1 d}, Disjoint (range a.a) (range b.a) →
    ∀ (S : Step D.outgoing E.outgoing a) (T : Step D.outgoing C.outgoing a),
    S.glue.old ∘ D.incoming.map = E.incoming.map →
    T.glue.old ∘ D.incoming.map = C.incoming.map →
    let P := S.glue
    let Q := T.glue
    let R := P.rounding
    let V := Q.rounding
    let I := range D.incoming.map ∪ range (D.outgoing.map ∘ b.a)
    ∃ (F : E.W.X ≃ₜ C.W.X) (t : ℝ) (U : Set D.W.X),
      0 < t ∧ t ≤ min R.radius V.radius ∧ Sharp.Aligned R V F t ∧
      (∀ y, matchesAt (Sharp.tests R id) (Sharp.tests V id) F y) ∧
      IsOpen U ∧ I ⊆ U ∧ EqOn (F ∘ P.old) Q.old U

end JointTopology.BallTube
