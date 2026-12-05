import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.DyadicSharpMaximal
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

/-- The distribution estimate in the dyadic good-λ lemma, including exponent zero.
The subset estimate uses the closed representatives of cubes in the fixed grid.
Both maximal functions use the half-open representatives of that grid. -/
def GoodLambdaDistribution : Prop :=
  ∀ {d : ℕ} (G : DyadicGridData d), IsDyadicGridValue G →
    ∀ (g : Point d → ℝ), LocallyIntegrable g volume →
    (0 ≤ᵐ[(volume : Measure (Point d))] g) →
    (∀ q : G.Index, Tendsto
      (fun n : ℕ => dyadicAverageValue g (G.cube (dyadicAncestorValue G q n)))
      atTop (𝓝 0)) →
    ∀ (w : Point d → ℝ), isWeightValue w →
    ∀ (C : ℝ≥0) (η : ℝ), 0 ≤ η →
    (∀ (q : G.Index) (E : Set (Point d)), MeasurableSet E →
      E ⊆ cubeSetValue (G.cube q) → 0 < volume E →
      weightMeasureValue w E / weightMeasureValue w (cubeSetValue (G.cube q)) ≤
        (C : ℝ≥0∞) * (volume E / volume (cubeSetValue (G.cube q))) ^ η) →
    ∀ (lam γ : ℝ≥0), 0 < lam → 0 < γ →
    weightMeasureValue w {x | ((2 : ℝ≥0∞) ^ d + 1) * (lam : ℝ≥0∞) <
        dyadicMaximalValue G g x ∧ dyadicSharpMaximalValue G g x ≤ (γ : ℝ≥0∞) * lam} ≤
      (C : ℝ≥0∞) * (γ : ℝ≥0∞) ^ η *
        weightMeasureValue w {x | (lam : ℝ≥0∞) < dyadicMaximalValue G g x}

end Specs.AN06.Weighted
