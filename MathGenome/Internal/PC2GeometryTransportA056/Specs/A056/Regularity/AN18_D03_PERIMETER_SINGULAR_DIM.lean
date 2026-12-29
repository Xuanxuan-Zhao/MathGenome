import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

open MeasureTheory Set
open scoped ENNReal

namespace A056.PerimeterSingularDimSpec

/-- The relative perimeter measure on U. Take the ambient image of the
singular set so the dimension is computed in the original Euclidean space. -/
def statement : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {U s : Set (E (m+1))}, MinimizesPerimeter U s →
    ∀ μ : Measure U, IsPerimeterMeasure s μ →
      (m ≤ 6 → ∀ x ∈ μ.support, IsSmoothSupportPoint m μ x) ∧
      (7 ≤ m → dimH (Subtype.val '' {x ∈ μ.support | ¬ IsSmoothSupportPoint m μ x}) ≤
        ((m - 7 : ℕ) : ℝ≥0∞))

end A056.PerimeterSingularDimSpec
