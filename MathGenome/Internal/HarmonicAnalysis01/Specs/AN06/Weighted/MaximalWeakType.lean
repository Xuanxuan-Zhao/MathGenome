import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

/-- Every weighted Lp input for an Ap weight is locally Lebesgue integrable. -/
def ApLocallyIntegrable : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ} {f : Point d → ℂ},
    isApValue p w → MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
    LocallyIntegrable f volume

/-- The weighted weak estimate for the uncentered cube maximal operator, with the
constant from the cube estimate and the concentric triple covering. -/
def ApCubeMaximalWeakType : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ} {f : Point d → ℂ},
    isApValue p w → MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
    ∀ (t : ℝ), 0 < t →
      weightMeasureValue w {x | ENNReal.ofReal t < cubeMaximalValue f x} ≤
        (apCharacteristicValue p w * ENNReal.ofReal 3 ^ ((d : ℝ) * p) *
          apCharacteristicValue p w) * ENNReal.ofReal t ^ (-p) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasureValue w

end Specs.AN06.Weighted
