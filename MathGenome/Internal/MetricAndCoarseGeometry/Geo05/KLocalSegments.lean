import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalSegments

/-! The based space used in the metric Cartan–Hadamard endpoint construction. -/

open unitInterval

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

abbrev IsLocalGeodesicWithSpeed (c : C(I, X)) (v : ℝ) : Prop :=
  LocalSegmentSpec.IsLocalGeodesicWithSpeed c v

abbrev IsLocalGeodesic (c : C(I, X)) : Prop :=
  LocalSegmentSpec.IsLocalGeodesic c

/-- Based constant-speed local geodesics with the induced uniform metric. -/
abbrev LocalGeodesic (o : X) :=
  LocalSegmentSpec.LocalGeodesic o

namespace LocalGeodesic

noncomputable abbrev metric (o : X) : MetricSpace (LocalGeodesic o) :=
  LocalSegmentSpec.LocalGeodesic.metric o

abbrev constant (o : X) : LocalGeodesic o :=
  LocalSegmentSpec.LocalGeodesic.constant o

abbrev endpoint {o : X} (c : LocalGeodesic o) : X :=
  LocalSegmentSpec.LocalGeodesic.endpoint c

/-- Uniform distance is the least upper bound of all the pointwise distances. -/
theorem dist_le_iff {o : X} (c d : LocalGeodesic o) (a : ℝ) :
    dist c d ≤ a ↔ ∀ t : I, dist (c.val t) (d.val t) ≤ a :=
  ContinuousMap.dist_le_iff_of_nonempty

end LocalGeodesic

end Geo05
