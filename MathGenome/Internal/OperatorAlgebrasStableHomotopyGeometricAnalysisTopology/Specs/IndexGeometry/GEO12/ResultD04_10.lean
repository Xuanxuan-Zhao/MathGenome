import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_09

open Set Filter
namespace Specs.IndexGeometry.GEO12.D04_10
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Yamabe _root_.IndexGeometry.GEO12.Sobolev

/-- Smooth convergence in the fixed conformal class, in its positive factor
coordinate. All orders are uniform on every compact coordinate set. -/
def result : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M], Closed M → 3 ≤ M.dim →
    ∀ (P : ChartPartition M) (g₀ : RiemannianMetric M), (∀ x, scalar g₀ x < 0) →
    ∃ (g : ℝ → RiemannianMetric M) (u : ℝ → M → ℝ)
      (G : RiemannianMetric M) (v : M → ℝ),
      flow P (Ici 0) g₀ g ∧ factor (Ici 0) g₀ g u ∧
      ScalarOn M univ v ∧ conformal g₀ G v ∧ volume P G = volume P g₀ ∧
      (∃ b : ℝ, b < 0 ∧ ∀ x, scalar G x = b) ∧
      ∀ (z : M) (K : Set (X M)), IsCompact K → K ⊆ (chart z).target →
        ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ t in atTop, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ k (u t ∘ (chart z).symm - v ∘ (chart z).symm) x‖ < ε

end Specs.IndexGeometry.GEO12.D04_10
