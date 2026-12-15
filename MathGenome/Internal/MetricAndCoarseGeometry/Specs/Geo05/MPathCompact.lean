import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPaths

/-! Compactness and endpoint fibres for the geodesic path space of D03.02. -/

open unitInterval

namespace Geo05.Specs.MPathCompact

open MPaths

universe u

def compactSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X],
    CompactSpace (geodesicPathValue X)

def continuous_eval : Prop :=
  ∀ {X : Type u} [MetricSpace X] (t : I),
    Continuous (evalValue (X := X) t)

def continuous_endpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    Continuous (endpointsValue (X := X))

def segment_equiv_endpoint_fibre : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y : X),
    ∃ e : SegmentSpec.GeodesicSegment x y ≃
        {γ : geodesicPathValue X // endpointsValue γ = (x, y)},
      Isometry e ∧ ∀ (p : SegmentSpec.GeodesicSegment x y) (t : I),
        evalValue t (e p).val = p.val t

def compact_endpoint_fibre : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] (z : X × X),
    IsCompact {γ : geodesicPathValue X | endpointsValue γ = z}

def surjective_endpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    Function.Surjective (endpointsValue (X := X))

end Geo05.Specs.MPathCompact
