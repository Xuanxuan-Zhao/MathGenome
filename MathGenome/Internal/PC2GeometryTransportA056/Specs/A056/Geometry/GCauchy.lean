import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSurfaceVariation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSegmentGain

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056.Geometry.GCauchySpec

def cauchy_projection : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m + 1 → 1 ≤ m →
    ∀ (K : ConvexBody V) (u : V), ‖u‖ = 1 →
      volume.real ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' (K : Set V)) =
        (1 / 2 : ℝ) * ∫ v : Metric.sphere (0 : V) 1, |⟪u, v.val⟫|
          ∂(mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1))

end A056.Geometry.GCauchySpec
