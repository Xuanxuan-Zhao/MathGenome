import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceEnds

namespace JointTopology.TraceMorse
open SmoothManifolds HandleData Set Topology
universe u v

def Joined {d : ℕ} {W : Body.{u} (d+1)} {Y : Body.{v} (d+1)}
    {L M : Closed.{u} d} {C : Cobordism L M} (F : Face W L) (D : Collared C)
    (i : W.X → Y.X) (j : C.W.X → Y.X) : Prop :=
  IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
  (∀ x y, i x = j y ↔ ∃ z, F.map z = x ∧ C.incoming.map z = y) ∧
  (∀ x ∉ range F.map, matchesAt (charts W.smooth) (charts Y.smooth) i x) ∧
  (∀ y ∉ range C.incoming.map, matchesAt (charts C.W.smooth) (charts Y.smooth) j y) ∧
  boundary Y.smooth = i '' (boundary W.smooth \ range F.map) ∪ j '' range C.outgoing.map ∧
  ∃ (U : Collar L.smooth W F.map) (r : ℝ), 0 < r ∧
    ∃ hr : r < min U.width D.left.width,
    ∃ e : L.X × Ioo (-r) r → Y.X,
      openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts Y.smooth) e ∧
      (∀ p (h : p.2.val ≤ 0), e p = i (U.j (p.1, ⟨-p.2.val, neg_nonneg.mpr h,
        lt_trans (by linarith [p.2.property.1]) (lt_min_iff.mp hr).1⟩))) ∧
      ∀ p (h : 0 ≤ p.2.val), e p = j (D.left.j (p.1, ⟨p.2.val, h,
        lt_trans p.2.property.2 (lt_min_iff.mp hr).2⟩))

namespace JoinContracts
def JoinedType := ∀ {d : ℕ} {W : Body.{u} (d+1)} {Y : Body.{v} (d+1)}
    {L M : Closed.{u} d} {C : Cobordism L M}, Face W L → Collared C →
    (W.X → Y.X) → (C.W.X → Y.X) → Prop
def JoinedValue : JoinedType.{u,v} := @Joined
def joinType : Prop :=
  ∀ {d : ℕ} {W : Body.{u} (d+1)} {Y : Body.{v} (d+1)}
    {L M : Closed.{u} d} {C : Cobordism L M} {F : Face W L} {D : Collared C}
    {i : W.X → Y.X} {j : C.W.X → Y.X} {B : Set W.X} {ks : List ℕ} {k : ℕ}
    {h : C.W.X → ℝ}, Joined (Y := Y) F D i j → Stage W B ks →
    range F.map = boundary W.smooth \ B → Height D [k] h → Stage Y (i '' B) (ks ++ [k])
end JoinContracts
end JointTopology.TraceMorse
