import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMeanWidth

open MeasureTheory Metric
namespace A056.Geometry.C06_01Spec

def isodiametric_and_mean_width : Prop :=
  ∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ K : ConvexBody (E n),
    let D := diam (K : Set (E n))
    let m := ∫ u : UnitSphere n, bodySupport K u.val ∂σ₀ n
    let V := volume.real (K : Set (E n))
    let isBall := ∃ c : E n, ∃ r : ℝ, 0 < r ∧ (K : Set (E n)) = closedBall c r
    V ≤ (κ n).toReal * (D / 2) ^ n ∧ V ≤ (κ n).toReal * m ^ n ∧
    ((interior (K : Set (E n))).Nonempty →
      (V = (κ n).toReal * (D / 2) ^ n ↔ isBall) ∧
      (V = (κ n).toReal * m ^ n ↔ isBall))

end A056.Geometry.C06_01Spec
