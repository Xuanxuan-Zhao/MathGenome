import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMotions

open MeasureTheory
namespace A056.Geometry.GMeanWidthSpec

def mean_width_inequality : Prop :=
  ∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ K : ConvexBody (E n),
    let m := ∫ u : UnitSphere n, bodySupport K u.val ∂σ₀ n
    0 ≤ m ∧ volume.real (K : Set (E n)) ≤ (κ n).toReal * m ^ n ∧
    ((interior (K : Set (E n))).Nonempty →
      (volume.real (K : Set (E n)) = (κ n).toReal * m ^ n ↔
        ∃ c : E n, ∃ r : ℝ, 0 < r ∧ (K : Set (E n)) = Metric.closedBall c r))

end A056.Geometry.GMeanWidthSpec
