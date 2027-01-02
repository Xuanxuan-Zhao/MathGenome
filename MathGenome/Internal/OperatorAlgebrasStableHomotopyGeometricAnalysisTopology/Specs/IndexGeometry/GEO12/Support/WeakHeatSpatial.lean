import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatEnergy

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace IndexGeometry.GEO12.Support.WeakHeat
open Specs.IndexGeometry.GEO12.WeakHeat

def spatialRegularitySpec : Prop :=
  ∀ {n : ℕ} (Q : Cylinder n) (L : Set (Point n)), IsCompact L → L ⊆ Q.region →
  ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
  ∀ (lam R : ℝ) (x : Point n), x ∈ Q.region → L ∈ 𝓝[Q.region] x →
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ patch Q x r ⊆ L ∧
  ∀ P, Parabolic Q P lam → CoeffBound Q L m P R →
  ∀ f u, Weak Q P f u → ∀ F : ℝ, 0 ≤ F → BoundedJet Q L m f F →
  let S := patch Q x r
  let N := (eLpNorm u 2 (volume.restrict L)).toReal + F
  ∃ g : Fin n → Scalar n, Equation P S k C N u g 0 f ∧
    Spatial S C N k u ∧ ∀ i, Spatial S C N k (g i)

end IndexGeometry.GEO12.Support.WeakHeat
