import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

open Filter

namespace Geo05.HFatTriangleConeSpec

universe u

/-- A linear lower bound on thickness survives in the cone at the given scales. -/
def exists_fat_triangle_in_cone : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    ∀ (T : ℕ → SegmentSpec.GeodesicTriangle X) (r : ℕ → ℝ)
      (hr : ∀ n, 0 < r n) (hrInf : Tendsto r atTop atTop)
      (c : ℝ), 0 < c →
    (∀ n, (T n).perimeter ≤ r n) →
    ∀ (p : ℕ → X), (∀ n, p n ∈ HSlimSpec.triangleSide (T n) 0) →
    (∀ n, ∀ q ∈ HSlimSpec.otherTriangleSides (T n) 0, c * r n ≤ dist (p n) q) →
    ∀ (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω),
      let o := fun n => (T n).v 0
      let C := ConeSpec.coneValue ω X o r hω hr hrInf
      letI := ConeSpec.metricValue ω X o r hω hr hrInf
      (∃ U : SegmentSpec.GeodesicTriangle C, ∃ z ∈ HSlimSpec.triangleSide U 0,
        ∀ q ∈ HSlimSpec.otherTriangleSides U 0, c ≤ dist z q) ∧
      ¬ TreeSpec.IsRealTree C

end Geo05.HFatTriangleConeSpec
