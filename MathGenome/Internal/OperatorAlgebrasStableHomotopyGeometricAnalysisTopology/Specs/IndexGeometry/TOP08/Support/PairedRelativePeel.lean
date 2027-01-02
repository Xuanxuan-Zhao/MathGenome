import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace IndexGeometry.TOP08.PairedRelativePeelSpec
open JointTopology Set
open SmoothManifolds
open JointTopology.HandleData JointTopology.SurgeryData

def Joined {d : ℕ} {A L N : HandleData.Closed.{0} d}
    (U : Cobordism A L) (V : Cobordism L N) (Z : Cobordism A N)
    (i : U.W.X → Z.W.X) (j : V.W.X → Z.W.X) : Prop :=
  IsSmoothEmbedding U.W.smooth Z.W.smooth i ∧
  IsSmoothEmbedding V.W.smooth Z.W.smooth j ∧
  (∀ x, matchesAt (charts U.W.smooth) (charts Z.W.smooth) i x) ∧
  (∀ x, matchesAt (charts V.W.smooth) (charts Z.W.smooth) j x) ∧
  Z.incoming.map = i ∘ U.incoming.map ∧
  Z.outgoing.map = j ∘ V.outgoing.map ∧
  (∀ x y, i x = j y ↔ ∃ z, U.outgoing.map z = x ∧ V.incoming.map z = y) ∧
  Function.Surjective (Sum.elim i j) ∧
  ∃ (l : Collar L.smooth U.W U.outgoing.map) (r : Collar L.smooth V.W V.incoming.map)
    (seam : L.X × Ioo (-l.width) r.width → Z.W.X),
    openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts Z.W.smooth) seam ∧
    (∀ p (h : p.2.val ≤ 0), seam p =
      i (l.j (p.1,⟨-p.2.val,neg_nonneg.mpr h,by simpa using neg_lt_neg p.2.property.1⟩))) ∧
    (∀ p (h : 0 ≤ p.2.val), seam p = j (r.j (p.1,⟨p.2.val,h,p.2.property.2⟩)))

def statement : Prop :=
  ∀ {d k q : ℕ}, 5 ≤ d → 2 ≤ k → 2 ≤ q →
  ∀ {A L M N : HandleData.Closed.{0} d}
    (I : Cobordism A L) (V : Cobordism L M) (D : Cobordism L N) (C : Cobordism A N)
    (b : Framing M k q) (S : Step V.outgoing D.outgoing b),
    S.glue.old ∘ V.incoming.map = D.incoming.map →
  ∀ (i : I.W.X → C.W.X) (j : D.W.X → C.W.X), Joined I D C i j →
    ∃ (Z : Cobordism A M) (u : I.W.X → Z.W.X) (v : V.W.X → Z.W.X)
      (R : Step Z.outgoing C.outgoing b),
      Joined I V Z u v ∧ R.endMap = S.endMap ∧
      (∀ x, R.glue.old (u x) = i x) ∧
      Disjoint (range i) (range R.glue.rounding.chart) ∧
      Disjoint (range u) (range Z.outgoing.map)

end IndexGeometry.TOP08.PairedRelativePeelSpec
