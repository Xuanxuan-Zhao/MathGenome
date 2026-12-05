import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry Specs.AN06.Weighted

/-- The integral of a nonnegative function to a power against the weight. -/
noncomputable def weightedMoment {d : ℕ} (p : ℝ) (w : Point d → ℝ)
    (f : Point d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, f x ^ p ∂weightMeasureValue w

/-- The estimate at the starting exponent applies to every pair with finite right-hand
integral. The control function has finite values, evaluated at the finite characteristic. -/
def WeightedExtrapolationHypothesis {d : ℕ} (p₀ : ℝ) (Φ : ℝ≥0 → ℝ≥0)
    (family : Set ((Point d → ℝ≥0∞) × (Point d → ℝ≥0∞))) : Prop :=
  ∀ ⦃F G⦄, (F, G) ∈ family →
    AEMeasurable F volume ∧ AEMeasurable G volume ∧
      ∀ W : Point d → ℝ, isApValue p₀ W → weightedMoment p₀ W G < ⊤ →
        weightedMoment p₀ W F ≤
          (Φ (apCharacteristicValue p₀ W).toNNReal : ℝ≥0∞) * weightedMoment p₀ W G

/-- The branch of Rubio de Francia extrapolation below the starting exponent.
The constant is uniform over families and over weights with a common characteristic bound. -/
def ExtrapolationBelow : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {p p₀ : ℝ}, 1 < p → p < p₀ →
    ∀ (Φ : ℝ≥0 → ℝ≥0), Monotone Φ → ∀ B : ℝ≥0, 1 ≤ B →
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ (family : Set ((Point d → ℝ≥0∞) × (Point d → ℝ≥0∞))),
        WeightedExtrapolationHypothesis p₀ Φ family →
        ∀ (w : Point d → ℝ), isApValue p w → apCharacteristicValue p w ≤ (B : ℝ≥0∞) →
          ∀ ⦃F G⦄, (F, G) ∈ family → MemLp G (ENNReal.ofReal p) (weightMeasureValue w) →
            MemLp F (ENNReal.ofReal p) (weightMeasureValue w) ∧
              weightedLpNormValue p w F ≤ (C : ℝ≥0∞) * weightedLpNormValue p w G

end Specs.FourierAN06.Weighted
