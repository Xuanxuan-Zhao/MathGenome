import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.CubeGeometry
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

/-- The lower bound for the relative weight of a measurable subset of a cube. -/
def ApSubsetBound : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, isApValue p w →
    ∀ (Q : CubeValue d) {E : Set (Point d)}, MeasurableSet E → E ⊆ cubeSetValue Q →
      (apCharacteristicValue p w)⁻¹ * (volume E / volume (cubeSetValue Q)) ^ p ≤
        weightMeasureValue w E / weightMeasureValue w (cubeSetValue Q)

/-- The quantitative doubling bound for concentric dilates. -/
def ApDoubling : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, isApValue p w →
    ∀ (Q : CubeValue d) {t : ℝ} (ht : 1 ≤ t),
      weightMeasureValue w (cubeSetValue (cubeDilateValue t (zero_lt_one.trans_le ht) Q)) ≤
        apCharacteristicValue p w * (ENNReal.ofReal t) ^ ((d : ℝ) * p) *
          weightMeasureValue w (cubeSetValue Q)

/-- Dual membership and the exact relation of the two characteristics. -/
def ApDuality : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 < p → isApValue p w →
    isApValue (holderConjugateValue p) (dualWeightValue p w) ∧
      apCharacteristicValue (holderConjugateValue p) (dualWeightValue p w) =
        (apCharacteristicValue p w) ^ (1 / (p - 1))

/-- The Muckenhoupt classes are increasing in the exponent. -/
def ApMonotone : Prop :=
  ∀ {d : ℕ} {p q : ℝ} {w : Point d → ℝ}, p ≤ q → isApValue p w → isApValue q w

end Specs.AN06.Weighted
