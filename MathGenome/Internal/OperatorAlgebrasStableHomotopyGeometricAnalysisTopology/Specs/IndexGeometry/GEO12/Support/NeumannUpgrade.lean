import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Sobolev.SobolevCompleteness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannPrincipal

open MeasureTheory ExpandedFA.Sobolev
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open scoped ENNReal

namespace Specs.IndexGeometry.GEO12.Neumann
open _root_.IndexGeometry.GEO12.Neumann

def upgrade : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 →
  ∀ (lam K : ℝ), 0 < lam → 0 < K → ∃ C : ℝ, 0 ≤ C ∧
  ∀ g : Cometric, MetricBounds g lam K →
  ∀ (v : ↥(hilbertDerivativeGraph ℝ ball 1)) (b : Lp ℝ p μ)
    (V : I → SpaceValue ℝ 4 ball 1 p) (R : ℝ),
    ‖b‖ ≤ R → (∀ i, ‖V i‖ ≤ R) →
    (∀ t : ↥(hilbertDerivativeGraph ℝ ball 1),
      (∫ x, density g x * (∑ i, ∑ j, g i j x * v.val (coordinateIndex j) x *
        t.val (coordinateIndex i) x) ∂μ) =
      (∫ x, b x * t.val (zeroIndex 4 1) x ∂μ) +
      ∑ i, ∫ x, (V i).val (zeroIndex 4 1) x * t.val (coordinateIndex i) x ∂μ) →
    ∀ z : SpaceValue ℝ 4 ball 2 2, z.val (zeroIndex 4 2) =ᵐ[μ] v.val (zeroIndex 4 1) →
    ∃ u : SpaceValue ℝ 4 ball 2 p, u.val (zeroIndex 4 2) =ᵐ[μ] v.val (zeroIndex 4 1) ∧
      ‖u‖ ≤ C * (R + ‖v‖ + ‖z‖)

end Specs.IndexGeometry.GEO12.Neumann
