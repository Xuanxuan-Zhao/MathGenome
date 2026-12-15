import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

open Filter unitInterval

namespace Geo05.ConeGeodesicSpec

open ConeSpec SegmentSpec

universe u

/-- Every asymptotic cone of a geodesic metric space is geodesic. -/
def coneGeodesic : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : ℕ → X) (r : ℕ → ℝ)
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop), Geodesic X →
    letI := metricValue ω X o r hω hr hrInf
    Geodesic (coneValue ω X o r hω hr hrInf)

/-- Any chosen coordinate segments, including the sides of triangles, descend at
the same normalized parameter to a segment in the cone. -/
def existsConeSegment : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ}
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop) (x y : sequenceValue X o r)
    (p : ∀ i, GeodesicSegment (x.val i) (y.val i)),
    letI := metricValue ω X o r hω hr hrInf
    ∃ z : I → sequenceValue X o r,
      (∀ t i, (z t).val i = (p i).val t) ∧
      ∃ q : GeodesicSegment (mkValue ω hω hr hrInf x) (mkValue ω hω hr hrInf y),
        ∀ t, q.val t = mkValue ω hω hr hrInf (z t)

end Geo05.ConeGeodesicSpec
