import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Ultralimit

open unitInterval

namespace Geo05.UltraGeodesicSpec

open SegmentSpec UltraDataSpec UltralimitSpec

universe u

/-- Arbitrary normalized coordinate segments give admissible sequences at every time,
and their quotient classes trace a normalized segment between the endpoint classes. -/
def existsUltralimitSegment : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o)
    (p : ∀ i, GeodesicSegment (x.val i) (y.val i)),
    letI := ultralimitMetricValue ω X o
    ∃ z : I → AdmissibleSequence X o,
      (∀ t i, (z t).val i = (p i).val t) ∧
      ∃ q : GeodesicSegment (ultralimitMkValue ω x) (ultralimitMkValue ω y),
        ∀ t, q.val t = ultralimitMkValue ω (z t)

/-- The geodesicity clause of D02.01 for a free ultrafilter. -/
def ultralimitGeodesic : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] (o : ∀ i, X i)
    (ω : Ultrafilter ℕ), FreeUltrafilter ω →
    (∀ i, Geodesic (X i)) →
    letI := ultralimitMetricValue ω X o
    Geodesic (ultralimitValue ω X o)

end Geo05.UltraGeodesicSpec
