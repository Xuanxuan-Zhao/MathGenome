import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularOperator

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals (Operator Kernel StandardKernel)
open Specs.AN06.Weighted (isApValue weightMeasureValue)

/-- The weighted weak endpoint for the initial unweighted L² action on tests. -/
def WeakOperatorTests : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
      StandardKernel T K α A →
      ∀ (w : Point d → ℝ), isApValue 1 w →
        ∃ C : ℝ≥0, ∀ (f : Point d → ℂ), ContDiff ℝ ∞ f →
          HasCompactSupport f → ∀ hf : MemLp f 2 volume, ∀ t : ℝ, 0 < t →
            weightMeasureValue w {x | t < ‖T (hf.toLp f) x‖} ≤
              ((C : ℝ≥0∞) / ENNReal.ofReal t) *
                ∫⁻ x, ‖f x‖ₑ ∂weightMeasureValue w

end Specs.FourierAN06.Weighted
