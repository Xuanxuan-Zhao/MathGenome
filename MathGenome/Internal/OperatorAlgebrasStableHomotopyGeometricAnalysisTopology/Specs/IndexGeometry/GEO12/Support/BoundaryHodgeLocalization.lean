import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryHodge

open scoped ENNReal
namespace Specs.IndexGeometry.GEO12.BoundaryHodge.Localization
open _root_.IndexGeometry.GEO12.BoundaryHodge

def gaffney : Prop :=
  ∀ (I : Type) [TopologicalSpace I] [CompactSpace I] (g : Metrics I)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ B : ℝ, 0 < B ∧ ∀ (t : I) (a : Field p) (f : Data k p), Absolute g t a f →
      ∃ u : Form (k+1) p, underlying u = a ∧ (∑ i, ‖u i‖) ≤ B * (‖a‖ + ‖f‖)

end Specs.IndexGeometry.GEO12.BoundaryHodge.Localization
