import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData

open MeasureTheory Set

namespace Specs.YeChenExp.MotionAtInfinity
open Base WeakData

/-- A plane Sobolev homeomorphism with a uniform distortion bound below one
has the same weak regularity and distortion bound near infinity, in the
reciprocal coordinates of its one-point extension. -/
def motion_at_infinity_type : Prop :=
  ∀ (h : ℂ ≃ₜ ℂ) (k : ℝ) (dx dy : ℂ → ℂ), k < 1 →
    HasWeakGradientOn univ h dx dy →
    (∀ᵐ z ∂planeArea, ‖wirtingerBar (dx z) (dy z)‖ ≤ k * ‖wirtinger (dx z) (dy z)‖) →
    ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ chartMapDomain h.onePointCongr .reciprocal .reciprocal ∧
      ∃ dx' dy' : ℂ → ℂ,
        HasWeakGradientOn (Metric.ball 0 r)
          (chartMap h.onePointCongr .reciprocal .reciprocal) dx' dy' ∧
        ∀ᵐ z ∂planeArea.restrict (Metric.ball 0 r),
          ‖wirtingerBar (dx' z) (dy' z)‖ ≤ k * ‖wirtinger (dx' z) (dy' z)‖

end Specs.YeChenExp.MotionAtInfinity
