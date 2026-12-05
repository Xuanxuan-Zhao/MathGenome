import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

/-- Reverse Hölder and the upper subset estimate with the same uniform exponent and constant. -/
def ApReverseHolderWithSubsetBound : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, isApValue p w →
    ∃ (r : ℝ) (C : ℝ≥0), 1 < r ∧
      (∀ Q : CubeValue d,
        (weightAverageValue (fun x => w x ^ r) Q) ^ (1 / r) ≤
          (C : ℝ≥0∞) * weightAverageValue w Q) ∧
      (∀ (Q : CubeValue d) {E : Set (Point d)}, MeasurableSet E → E ⊆ cubeSetValue Q →
        weightMeasureValue w E / weightMeasureValue w (cubeSetValue Q) ≤
          (C : ℝ≥0∞) * (volume E / volume (cubeSetValue Q)) ^ (1 - 1 / r))

/-- Every weight in A_p for p > 1 belongs to A_q for some 1 < q < p. -/
def ApOpenProperty : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 < p → isApValue p w →
    ∃ q : ℝ, 1 < q ∧ q < p ∧ isApValue q w

end Specs.AN06.Weighted
