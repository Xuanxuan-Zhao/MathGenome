import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedMeasure
import Mathlib.MeasureTheory.Measure.Support

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056.Geometry.C04_08Spec

def minkowskiExistence : Prop :=
  ∀ {m : ℕ}, 1 ≤ m →
    ∀ (μ : Measure (Metric.sphere (0 : E (m+1)) 1)) [IsFiniteMeasure μ], μ ≠ 0 →
    let realizes := fun K : ConvexBody (E (m+1)) =>
      (interior (K : Set (E (m+1)))).Nonempty ∧
      (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : E (m+1)) 1)) = μ
    let balanced := (∫ u, u.val ∂μ) = 0 ∧
      ∀ e : E (m+1), ‖e‖ = 1 → 0 < μ {u | ⟪e, u.val⟫ ≠ 0}
    ((∃ K, realizes K) ↔ balanced) ∧
      (balanced → μ.support.Finite → ∃ K : ConvexBody (E (m+1)), IsPolytope (K : Set (E (m+1))) ∧ realizes K)

end A056.Geometry.C04_08Spec
