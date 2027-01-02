import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow

namespace Specs.IndexGeometry.GEO12.Avoidance
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.MeanFlow

/-- Propagation of every lower bound on pairwise distances, including the
attained minimum for nonempty compact slices. The two intervals may differ. -/
def distanceBound : Prop :=
  ∀ {M N : Manifold} {m : ℕ} {I J : Set ℝ}
    {F : ℝ → M → Ambient m} {G : ℝ → N → Ambient m},
    closedMCF I F → closedMCF J G → ∀ {a b : ℝ}, a ∈ I → a ∈ J →
    b ∈ I → b ∈ J → a ≤ b → ∀ r : ℝ, (∀ x y, r ≤ dist (F a x) (G a y)) →
    ∀ x y, r ≤ dist (F b x) (G b y)

def disjoint : Prop :=
  ∀ {M N : Manifold} {m : ℕ} {I J : Set ℝ}
    {F : ℝ → M → Ambient m} {G : ℝ → N → Ambient m},
    closedMCF I F → closedMCF J G → ∀ {a b : ℝ}, a ∈ I → a ∈ J →
    b ∈ I → b ∈ J → a ≤ b → Disjoint (Set.range (F a)) (Set.range (G a)) →
    Disjoint (Set.range (F b)) (Set.range (G b))

end Specs.IndexGeometry.GEO12.Avoidance
