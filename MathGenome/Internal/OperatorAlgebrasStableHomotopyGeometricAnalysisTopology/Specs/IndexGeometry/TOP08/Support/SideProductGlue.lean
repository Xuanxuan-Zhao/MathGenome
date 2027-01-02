import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideCancelProduct

namespace IndexGeometry.TOP08.SideMorse.Product.Gluing
open JointTopology HandleData MorseData Set Topology SmoothManifolds
universe u
variable {d : ℕ}

def Band (C : Region.{u} d) (g : C.W.X → ℝ) (U : Set C.W.X) (a c : ℝ)
    (j : U × Icc a c → C.W.X) : Prop :=
  IsEmbedding j ∧ range j = slab g a c ∧
  (∀ z, matchesAt (pair (plotsOn C U) (ambient Subtype.val)) (charts C.W.smooth) j z) ∧
  (∀ x t, g (j (x,t)) = t.val) ∧
  ∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val → ∃ x,
    ∀ (u : Icc a c) (v : unitInterval), u.val = v.val → j (x,u) = C.side (p,v)

def glueType : Prop :=
  ∀ {d : ℕ} {C : Region.{u} d} {g : C.W.X → ℝ} {U V : Set C.W.X}
    {a b c e : ℝ}, Continuous g → 0 ≤ a → a < b → b < c → c < e → e ≤ 1 →
    ∀ (i : U × Icc a c → C.W.X) (j : V × Icc b e → C.W.X),
    Band C g U a c i → Band C g V b e j →
    ∃ (k : U × Icc a e → C.W.X) (F : U → V), Band C g U a e k ∧
      Function.Surjective F ∧
      (∀ x (t : Icc a e) (s : Icc a c), t.val = s.val → t.val ≤ b → k (x,t) = i (x,s)) ∧
      (∀ x (t : Icc a e) (s : Icc b e), t.val = s.val → c ≤ t.val → k (x,t) = j (F x,s))

end IndexGeometry.TOP08.SideMorse.Product.Gluing
