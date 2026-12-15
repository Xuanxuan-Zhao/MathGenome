import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim

namespace Geo05.ImageRaySpec

open Set

universe u v

/-- D01.05: one bound works for the image of every based ray with the given
quasi-isometry constants and target slimness. -/
def image_ray : Prop :=
  ∀ δ lam ε : ℝ, 0 ≤ δ → 1 ≤ lam → 0 ≤ ε →
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [ProperSpace Y],
        SegmentSpec.Geodesic Y → HSlimSpec.UniformlySlim Y δ →
        ∀ (f : X → Y), Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε f →
          ∀ {o : X} (α : SegmentSpec.GeodesicRay o),
            ∃ β : SegmentSpec.GeodesicRay (f o),
              (∀ s, ∃ t, dist (f (α.val s)) (β.val t) ≤ R) ∧
              (∀ t, ∃ s, dist (β.val t) (f (α.val s)) ≤ R) ∧
              Metric.hausdorffEDist (range (f ∘ α.val)) (range β.val) ≤ ENNReal.ofReal R

end Geo05.ImageRaySpec
