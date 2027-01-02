import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryNeumann

open scoped ENNReal
namespace Specs.IndexGeometry.GEO12.Neumann
open _root_.IndexGeometry.GEO12.Neumann

def principal : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 → ∀ (r : ℕ) (B : Model p)
    (lam K : ℝ), 0 < lam → 0 < K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ g, MetricBounds g lam K →
      Isomorphism B g (0 : Drift r) C ∧
      ∀ (u v : W r 2 p) (f f' : Bulk r p) (h : Edge r B),
        Centered g (val u) → Centered g (val v) →
        Green g 0 (val u) (grad₂ u) f h → Green g 0 (val v) (grad₂ v) f' h →
        ‖u - v‖ ≤ C * ‖f - f'‖

end Specs.IndexGeometry.GEO12.Neumann
