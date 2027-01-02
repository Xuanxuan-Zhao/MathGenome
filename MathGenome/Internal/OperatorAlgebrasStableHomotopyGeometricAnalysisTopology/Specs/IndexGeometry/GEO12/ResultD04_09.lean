import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev

open Set
namespace Specs.IndexGeometry.GEO12.D04_09
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Yamabe _root_.IndexGeometry.GEO12.Sobolev

def result : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M], Closed M → 3 ≤ M.dim →
    ∀ (P : ChartPartition M) (g₀ : RiemannianMetric M),
    ∃ (g : ℝ → RiemannianMetric M) (u : ℝ → M → ℝ),
      flow P (Ici 0) g₀ g ∧ factor (Ici 0) g₀ g u ∧
      ∀ S : ℝ, 0 ≤ S →
        (∃ l h : ℝ, 0 < l ∧ l ≤ h ∧ ∀ t ∈ Icc 0 S, ∀ x, u t x ∈ Icc l h) ∧
        ∀ (z : M) (K : Set (X M)), IsCompact K → K ⊆ (chart z).target →
          ∀ k : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ k (u t ∘ (chart z).symm) x‖ ≤ C

end Specs.IndexGeometry.GEO12.D04_09
