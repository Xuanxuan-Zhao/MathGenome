import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltAlgebra

open MeasureTheory
open scoped ENNReal
namespace A056.TiltSpec

def projectionDeficit : Prop :=
  ∀ {N m : ℕ} (S P : G N m),
    0 ≤ 1 - planeJacobian P.val S ∧
    1 - planeJacobian P.val S ≤ projectionGapSq S P / 2

/-- The height above q+P is the norm of the normal component of x-q. -/
def heightToTilt : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m < N → ∃ C : ℝ, 0 < C ∧
    ∀ (a : E N) (r : ℝ), 0 < r →
    ∀ (V : Varifold (Metric.ball a r) m) (H : ↥(Metric.ball a r) → E N),
    V.IsIntegral → V.HasBoundedMeanCurvature H →
    ∀ (q : E N) (P : G N m),
    V.tilt P a (r / 2) ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (r⁻¹ ^ 2) *
        (∫⁻ x, ENNReal.ofReal (‖perpProj P (x.val - q)‖ ^ 2) ∂V.weight) +
       ENNReal.ofReal (r ^ 2) *
        (∫⁻ x, ENNReal.ofReal (‖H x‖ ^ 2) ∂V.weight)) / ENNReal.ofReal r ^ m

end A056.TiltSpec
