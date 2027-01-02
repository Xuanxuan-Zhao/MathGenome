import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace IndexGeometry.TOP08.PairedStripInterchangeSpec
open JointTopology JointTopology.HandleData JointTopology.SurgeryData Set

def statement : Prop :=
  ∀ {d k q : ℕ} {A M N : HandleData.Closed.{0} d}
    {Z : Cobordism A M} {C : Cobordism A N} {b : Framing M k q},
    5 ≤ d → 2 ≤ k → 2 ≤ q →
    ∀ R : Step Z.outgoing C.outgoing b,
    R.glue.old ∘ Z.incoming.map = C.incoming.map →
    ∀ K : Set Z.W.X, IsCompact K → Disjoint K (range Z.outgoing.map) →
    Disjoint (R.glue.old '' K) (range R.glue.rounding.chart) →
    ∀ {X : Body.{0} (d+1)} [CompactSpace X.X] (H : Face X M) (s : Layer X Z.W M),
    (∀ x, (s.foot x).val = H.map x) → (∀ x, s.strip (x,1) = Z.outgoing.map x) →
    K ⊆ range s.old →
    ∀ B : Set X.X, IsCompact B → Disjoint B (range (H.map ∘ b.a)) →
    ∃ (Y : Body.{0} (d+1)) (G : Face Y N) (T : Step H G b) (t : Layer Y C.W N),
      T.endMap = R.endMap ∧ Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      (∀ x, (t.foot x).val = G.map x) ∧ (∀ x, t.strip (x,1) = C.outgoing.map x) ∧
      ∀ u, s.old u ∈ K → t.old (T.glue.old u) = R.glue.old (s.old u)

end IndexGeometry.TOP08.PairedStripInterchangeSpec
