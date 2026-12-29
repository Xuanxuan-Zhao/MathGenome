import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology

namespace A056.ConeStrataSpec

def coneStrata : Prop :=
  ∀ {n m : ℕ} (_ : 0 < m) (_ : m < n) {S A : Set (E n)},
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    A ⊆ S → MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A →
    H m A < ∞ → ∀ ε : ℝ, 0 < ε →
    ∃ F : Set (G n m), F.Finite ∧
      ∃ B : G n m → ℚ → Set (E n),
        (∀ W ∈ F, ∀ q : ℚ, 0 < (q : ℝ) →
          B W q ⊆ A ∧ MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] (B W q) ∧
          ∃ V : G n (n - m), ∀ x ∈ B W q, ∀ r : ℝ, 0 < r → r < (q : ℝ) →
            H m (A ∩ ball x r ∩ X x V (1/4)) ≤ ENNReal.ofReal ε * ENNReal.ofReal (r/4) ^ m) ∧
        ∀ x ∈ A, (∃ P : G n m, ∀ a : ℝ, 0 < a →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r ^ m)⁻¹ *
            H m ((S ∩ ball x r) \ (X x P a ∪ {x}))) (𝓝[>] 0) (𝓝 0)) →
          ∃ W ∈ F, ∃ q : ℚ, 0 < (q : ℝ) ∧ x ∈ B W q

end A056.ConeStrataSpec
