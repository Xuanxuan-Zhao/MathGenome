import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry Specs.AN06.Weighted

/-- The initial weighted estimate on all pairs of the family with finite right-hand side.
Integrals against the weight measure are the integrals with density (W). -/
def ExtrapolationHypothesis {d : ℕ} (p₀ : ℝ) (Φ : ℝ≥0 → ℝ≥0)
    (family : Set ((Point d → ℝ≥0∞) × (Point d → ℝ≥0∞))) : Prop :=
  ∀ F G, (F, G) ∈ family → Measurable F → Measurable G →
    ∀ W : Point d → ℝ, isApValue p₀ W →
      (∫⁻ x, G x ^ p₀ ∂weightMeasureValue W) < ⊤ →
      (∫⁻ x, F x ^ p₀ ∂weightMeasureValue W) ≤
        (Φ (apCharacteristicValue p₀ W).toNNReal : ℝ≥0∞) *
          (∫⁻ x, G x ^ p₀ ∂weightMeasureValue W)

/-- AN06-D05-11 for (p₀ < p). The constant is uniform in the family, the pair,
and all weights with the given characteristic bound. -/
def ExtrapolateAbove : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {p₀ p : ℝ}, 1 < p₀ → p₀ < p →
    ∀ (Φ : ℝ≥0 → ℝ≥0), Monotone Φ →
    ∀ B : ℝ≥0, 1 ≤ B →
      ∃ C : ℝ≥0, ∀ family : Set ((Point d → ℝ≥0∞) × (Point d → ℝ≥0∞)),
        ExtrapolationHypothesis p₀ Φ family →
        ∀ (w : Point d → ℝ), isApValue p w → apCharacteristicValue p w ≤ (B : ℝ≥0∞) →
        ∀ F G, (F, G) ∈ family → Measurable F → Measurable G →
          MemLp G (ENNReal.ofReal p) (weightMeasureValue w) →
          MemLp F (ENNReal.ofReal p) (weightMeasureValue w) ∧
            weightedLpNormValue p w F ≤ (C : ℝ≥0∞) * weightedLpNormValue p w G

end Specs.FourierAN06.Weighted
