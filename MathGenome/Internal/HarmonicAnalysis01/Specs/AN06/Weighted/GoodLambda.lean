import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.GoodLambdaDistribution

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

/-- The strong weighted estimate with finiteness of every truncated distribution integral.
The constant is uniform over grids, weights satisfying the subset bound on the chosen
grid, and inputs. -/
def GoodLambdaNorm : Prop :=
  ∀ (d : ℕ) (C : ℝ≥0) (η : ℝ), 0 < η →
    ∀ (u : ℝ), 0 < u →
    ∃ K : ℝ≥0, ∀ (G : DyadicGridData d), IsDyadicGridValue G →
      ∀ (g : Point d → ℝ), LocallyIntegrable g volume →
      (0 ≤ᵐ[(volume : Measure (Point d))] g) →
      (∀ q : G.Index, Tendsto
        (fun n : ℕ => dyadicAverageValue g (G.cube (dyadicAncestorValue G q n)))
        atTop (𝓝 0)) →
      ∀ (w : Point d → ℝ), isWeightValue w →
      (∀ (q : G.Index) (E : Set (Point d)), MeasurableSet E →
        E ⊆ cubeSetValue (G.cube q) → 0 < volume E →
        weightMeasureValue w E / weightMeasureValue w (cubeSetValue (G.cube q)) ≤
          (C : ℝ≥0∞) * (volume E / volume (cubeSetValue (G.cube q))) ^ η) →
      (∀ L : ℝ, 0 < L →
        (∫⁻ t in Ioo 0 L, ENNReal.ofReal (t ^ (u - 1)) *
          weightMeasureValue w {x | ENNReal.ofReal t < dyadicMaximalValue G g x}) < ⊤) →
      weightedLpNormValue u w (dyadicMaximalValue G g) ≤
        (K : ℝ≥0∞) * weightedLpNormValue u w (dyadicSharpMaximalValue G g)

/-- Both conclusions of the dyadic good-λ lemma. -/
def GoodLambda : Prop := GoodLambdaDistribution ∧ GoodLambdaNorm

end Specs.AN06.Weighted
