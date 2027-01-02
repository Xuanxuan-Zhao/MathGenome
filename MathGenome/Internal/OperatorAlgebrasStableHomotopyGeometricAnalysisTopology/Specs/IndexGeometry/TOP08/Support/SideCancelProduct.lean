import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideCancellation

namespace IndexGeometry.TOP08.SideMorse
open JointTopology HandleData MorseData Set Topology SmoothManifolds
universe u

def cancelProductType : Prop :=
  ∀ {d : ℕ} {C : Region.{u} d} (H : Height C) {a c : ℝ},
    0 ≤ a → a < c → c ≤ 1 → ∀ (g : C.W.X → ℝ) (S : Set C.W.X),
    IsCompact S → MapsTo H.h S (Ioo a c) → MapsTo g S (Ioo a c) →
    EqOn g H.h Sᶜ → IsSmoothReal C.W.smooth g → regular C g a c →
    ∃ (j : level H.h a × Icc a c → C.W.X) (F : level H.h a → level H.h c),
      IsEmbedding j ∧ range j = slab H.h a c ∧
      (∀ z, matchesAt (pair (plotsOn C (level H.h a)) (ambient Subtype.val))
        (charts C.W.smooth) j z) ∧ Function.Surjective F ∧
      (∀ x t, g (j (x,t)) = t.val) ∧
      (∃ L : ℝ, a < L ∧ ∀ x (t : Icc a c), t.val ≤ L →
        j (x,t) = H.flow.move x.val t.val) ∧
      (∃ R : ℝ, R < c ∧ ∀ x (t : Icc a c), R ≤ t.val →
        j (x,t) = H.flow.move (F x).val t.val) ∧
      ∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val → ∃ x,
        ∀ (u : Icc a c) (v : unitInterval), u.val = v.val → j (x,u) = C.side (p,v)

end IndexGeometry.TOP08.SideMorse
