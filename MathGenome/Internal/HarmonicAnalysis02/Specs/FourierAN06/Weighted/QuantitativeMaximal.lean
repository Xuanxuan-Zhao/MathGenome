import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry Specs.AN06.Weighted

/-- A finite bound for the uncentered cube maximal operator that is uniform over weights
with bounded Muckenhoupt characteristic. -/
def QuantitativeCubeMaximalBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {p : ℝ}, 1 < p → ∀ B : ℝ≥0, 1 ≤ B →
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ (w : Point d → ℝ), isApValue p w → apCharacteristicValue p w ≤ (B : ℝ≥0∞) →
        ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
          weightedLpNormValue p w (cubeMaximalValue f) ≤
            (C : ℝ≥0∞) * weightedLpNormValue p w f

end Specs.FourierAN06.Weighted
