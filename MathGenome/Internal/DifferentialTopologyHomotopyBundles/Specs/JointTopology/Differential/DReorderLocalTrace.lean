import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderPatchSquare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace JointTopology.Reorder.Sort
open HandleData SurgeryData Set Topology
universe u

def localTraceType : Prop :=
  ∀ {d : ℕ} {A L : Closed.{u} d} (C : Cobordism A L),
    ∃ i : L.X × unitInterval → C.W.X, IsEmbedding i ∧
      (∀ x, i (x,1) = C.outgoing.map x) ∧
      ∀ {k q : ℕ}, 0 < k → 0 < q → ∀ (a : Framing L k q) (F : Set L.X),
        IsCompact F → Disjoint (range a.a) F →
        ∃ (M : Closed.{u} d) (E : Cobordism A M) (s : Step C.outgoing E.outgoing a)
          (z : Framing M q k) (B : Set L.X) (K : Set C.W.X),
          s.glue.old ∘ C.incoming.map = E.incoming.map ∧ Patchwork.Local s.glue K ∧
          Disjoint (range C.incoming.map) K ∧ IsCompact B ∧ Disjoint B F ∧
          K ⊆ i '' (B ×ˢ univ) ∧ range s.endMap.insert ⊆ range z.a ∧
          ∀ x : complement a, x.val ∈ B → s.endMap.keep x ∈ range z.a

end JointTopology.Reorder.Sort
