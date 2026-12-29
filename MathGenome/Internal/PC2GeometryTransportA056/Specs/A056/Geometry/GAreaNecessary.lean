import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMixedMeasure

open MeasureTheory
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GAreaNecessarySpec

def surface_interior_iff : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ K : ConvexBody V,
    let μ := (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1))
    (interior (K : Set V)).Nonempty ↔
      (∫ x, x.val ∂μ) = 0 ∧ ∀ e : V, ‖e‖ = 1 → 0 < μ {x | ⟪e, x.val⟫ ≠ 0}

end A056.Geometry.GAreaNecessarySpec
