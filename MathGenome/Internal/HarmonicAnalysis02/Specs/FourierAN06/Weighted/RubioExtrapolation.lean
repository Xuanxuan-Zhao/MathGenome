import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.ExtrapolateBelow

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry Specs.AN06.Weighted

/-- Rubio de Francia extrapolation (AN06-D05-11). The constant is uniform over
families, pairs and weights with a common bound on their Muckenhoupt characteristic. -/
def RubioExtrapolation : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {p₀ p : ℝ}, 1 < p₀ → 1 < p →
    ∀ (Φ : ℝ≥0 → ℝ≥0), Monotone Φ → ∀ B : ℝ≥0, 1 ≤ B →
      ∃ C : ℝ≥0, 1 ≤ C ∧
        ∀ (family : Set ((Point d → ℝ≥0∞) × (Point d → ℝ≥0∞))),
          WeightedExtrapolationHypothesis p₀ Φ family →
          ∀ (w : Point d → ℝ), isApValue p w →
            apCharacteristicValue p w ≤ (B : ℝ≥0∞) →
            ∀ ⦃F G⦄, (F, G) ∈ family → MemLp G (ENNReal.ofReal p) (weightMeasureValue w) →
              MemLp F (ENNReal.ofReal p) (weightMeasureValue w) ∧
                weightedLpNormValue p w F ≤ (C : ℝ≥0∞) * weightedLpNormValue p w G

end Specs.FourierAN06.Weighted
