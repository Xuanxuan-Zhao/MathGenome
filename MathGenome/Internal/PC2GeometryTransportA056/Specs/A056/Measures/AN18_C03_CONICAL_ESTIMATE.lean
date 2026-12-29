import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory Metric
open scoped ENNReal

namespace A056.ConicalEstimateSpec

def localBound : Prop :=
  ∀ {n m : ℕ} {A : Set (E n)} (V : G n (n - m)) {s R ε : ℝ},
    0 < m → m < n → MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A → PurelyUnrectifiable m A →
    H m A < ⊤ → 0 < s → s < 1 → 0 < R → 0 ≤ ε →
    (∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      H m (A ∩ ball x r ∩ X x V s) ≤ ENNReal.ofReal (ε * (r * s)^m)) →
    ∀ a : E n, H m (A ∩ ball a (R/6)) ≤ ENNReal.ofReal (2 * 25^m * ε * R^m)

def small : Prop :=
  ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧
  ∀ {n : ℕ} {A : Set (E n)} (V : G n (n - m)) {s R ε : ℝ},
    0 < m → m < n → MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A → PurelyUnrectifiable m A →
    H m A < ⊤ → 0 < s → s < 1 → 0 < R → 0 ≤ ε →
    (∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      H m (A ∩ ball x r ∩ X x V s) ≤ ENNReal.ofReal (ε * (r * s)^m)) →
    ε < δ → H m A = 0

end A056.ConicalEstimateSpec
