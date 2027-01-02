import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideCancelProduct

namespace IndexGeometry.TOP08.SideMorse.Product.InteriorSpec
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

def interiorType : Prop :=
  ∀ {d : ℕ} {C : Region.{u} d} {g : C.W.X → ℝ} {a c : ℝ},
    0 < a → a < c → c < 1 → IsSmoothReal C.W.smooth g → regular C g a c →
    Disjoint (slab g a c) (boundary C.W.smooth) →
    (∃ w : Radius, ∀ p : C.S.X × Radius, p.2.val < w.val →
      ∀ v : unitInterval, g (C.side (p,v)) = v.val) →
    ∃ j : level g a × Icc a c → C.W.X, Band C g (level g a) a c j

end IndexGeometry.TOP08.SideMorse.Product.InteriorSpec
