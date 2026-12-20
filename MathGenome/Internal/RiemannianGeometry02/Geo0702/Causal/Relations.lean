import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Conventions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Relations

set_option autoImplicit false

namespace Geo0702.Causal

abbrev Chronological.{u} : Specs.Geo0702.Causal.Relations.ChronologicalType.{u} :=
  @Specs.Geo0702.Causal.Relations.Chronological.{u}

abbrev CausalReachable.{u} : Specs.Geo0702.Causal.Relations.CausalReachableType.{u} :=
  @Specs.Geo0702.Causal.Relations.CausalReachable.{u}

abbrev chronologicalFuture.{u} : Specs.Geo0702.Causal.Relations.chronologicalFutureType.{u} :=
  @Specs.Geo0702.Causal.Relations.chronologicalFuture.{u}

abbrev chronologicalPast.{u} : Specs.Geo0702.Causal.Relations.chronologicalPastType.{u} :=
  @Specs.Geo0702.Causal.Relations.chronologicalPast.{u}

end Geo0702.Causal
