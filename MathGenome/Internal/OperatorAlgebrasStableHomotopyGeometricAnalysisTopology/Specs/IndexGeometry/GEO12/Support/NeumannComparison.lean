import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryNeumann

open MeasureTheory
open scoped ENNReal
namespace Specs.IndexGeometry.GEO12.Neumann
open _root_.IndexGeometry.GEO12.Neumann

def comparison : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 → ∀ (r : ℕ) (B : Model p)
    (lam K : ℝ), 0 < lam → 0 < K → ∃ δ : ℝ, 0 < δ ∧
    ∀ g, MetricBounds g lam K → ∀ A : Drift r, Coulomb g A → size A < δ →
    ∀ (f : Bulk r p) (h : Edge r B) (u : W r 2 p), Green g A (val u) (grad₂ u) f h →
      (∀ v : W r 1 2, Green g A (val v) (grad₁ v) f h →
        ∃ c : Fin r → ℝ, ∀ k, val v k =ᵐ[μ] fun x => val u k x + c k) ∧
      (∀ v : W r 2 p, Green g A (val v) (grad₂ v) f h →
        ∃ c : Fin r → ℝ, ∀ k, val v k =ᵐ[μ] fun x => val u k x + c k)

end Specs.IndexGeometry.GEO12.Neumann
