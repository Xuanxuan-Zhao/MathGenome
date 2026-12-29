import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOrthogonalSlices

open MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace
namespace A056.Geometry.GSegmentGainSpec

def volume_add_segment : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (K : Set X), IsCompact K → Convex ℝ K → ∀ (e : X), ‖e‖ = 1 →
    ∀ (t : ℝ), 0 ≤ t →
    volume (K + t • segment ℝ (0 : X) e) =
      volume K + ENNReal.ofReal t * volume ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto '' K)

end A056.Geometry.GSegmentGainSpec
