import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatEnergy

open Set MeasureTheory
namespace IndexGeometry.GEO12.Support.WeakHeat
open Specs.IndexGeometry.GEO12.WeakHeat

def localEmbeddingSpec : Prop :=
  ∀ (n k : ℕ), ∃ d : ℕ, ∀ (Q : Cylinder n) (x : Point n) (r : ℝ),
    x ∈ Q.region → 0 < r → patch Q x r ⊆ Q.region → ∀ C : ℝ, 0 < C →
    ∃ (U : Set (Point n)) (D : ℝ), IsOpen U ∧ x ∈ U ∧
      U ∩ Q.region ⊆ patch Q x r ∧ 0 < D ∧
      ∀ (u : Scalar n) (N : ℝ), 0 ≤ N → Reg (patch Q x r) fullAxes C N d u →
      ∃ v : Scalar n, v =ᵐ[volume.restrict (U ∩ Q.region)] u ∧
        ContDiffOn ℝ k v (U ∩ Q.region) ∧ BoundedJet Q (U ∩ Q.region) k v (D*N)

end IndexGeometry.GEO12.Support.WeakHeat
