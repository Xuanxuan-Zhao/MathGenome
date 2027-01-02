import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryNeumann

open MeasureTheory
open scoped ENNReal
namespace Specs.IndexGeometry.GEO12.Neumann
open _root_.IndexGeometry.GEO12.Neumann

def drift : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 → ∀ (r : ℕ) (B : Model p)
    (lam K : ℝ), 0 < lam → 0 < K → ∃ M : ℝ, 0 < M ∧
    ∀ g, MetricBounds g lam K → ∀ A : Drift r, Coulomb g A →
      (∃ R : W r 2 p →L[ℝ] Bulk r p, ‖R‖ ≤ M * size A ∧
        (∀ (f : Bulk r p) (h : Edge r B), Compatible g f h →
          ∀ u, Compatible g (f + R u) h) ∧
        ∀ (u : W r 2 p) (f : Bulk r p) (h : Edge r B),
          Green g A (val u) (grad₂ u) f h ↔ Green g 0 (val u) (grad₂ u) (f + R u) h) ∧
      ∀ (f : Bulk r p) (h : Edge r B) (u : W r 2 p), Green g A (val u) (grad₂ u) f h →
        ∀ c : Fin r → ℝ, ∃ w : W r 2 p, (∀ k, val w k =ᵐ[μ] fun x => val u k x + c k) ∧
          Green g A (val w) (grad₂ w) f h

end Specs.IndexGeometry.GEO12.Neumann
