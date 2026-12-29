import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

open MeasureTheory Set
open scoped ENNReal
namespace A056.ConstantRatioBoundaryConeSpec

def conclusion : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {s : Set (E (m+1))}, GloballyMinimizesPerimeter s →
    (∀ r t : ℝ, 0 < r → 0 < t →
      perimeter s (Metric.ball 0 r) / ENNReal.ofReal r ^ m =
      perimeter s (Metric.ball 0 t) / ENNReal.ofReal t ^ m) →
    (∀ f : E (m+1) → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ x, characteristic s x * (((m+1 : ℕ) : ℝ) * f x + fderiv ℝ f x x)
        ∂euclideanVolume (m+1)) = 0) ∧
    IsSetCone s ∧
    ∃ A : Set (E (m+1)), MeasurableSet A ∧ A ⊆ Metric.sphere 0 1 ∧
      ∀ᵐ x ∂euclideanVolume (m+1), characteristic s x = characteristic A (‖x‖⁻¹ • x)

end A056.ConstantRatioBoundaryConeSpec
