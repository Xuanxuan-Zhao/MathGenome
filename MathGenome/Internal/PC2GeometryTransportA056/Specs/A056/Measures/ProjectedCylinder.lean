import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory Metric
open scoped ENNReal

namespace A056.ProjectedCylinderSpec

def projectedCylinder : Prop :=
  ∀ {n m : ℕ} {A : Set (E n)} (V : G n (n - m)) {s R ε : ℝ},
    0 < m → m < n → NullMeasurableSet A (H m) → PurelyUnrectifiable m A →
    H m A < ⊤ → 0 < s → s < 1 → 0 < R → 0 ≤ ε →
    (∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      H m (A ∩ ball x r ∩ X x V s) ≤ ENNReal.ofReal (ε * (r * s)^m)) →
    ∀ a : E n, ∃ N : Set (E n), H m N = 0 ∧
      ∀ x ∈ (A ∩ ball a (R / 6)) \ N, ∃ h : ℝ, 0 < h ∧ h ≤ R / 3 ∧
        H m ((A ∩ ball a (R / 6)) ∩ {z | ‖perpProj V (z - x)‖ < s*h/4}) ≤
          ENNReal.ofReal (2 * ε * (5*h*s/2)^m)

end A056.ProjectedCylinderSpec
