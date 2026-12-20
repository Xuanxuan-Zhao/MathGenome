import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0610
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0610FlatRealization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0610MarkedCongruence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0610QuadricRealization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.SpaceNecessity

set_option autoImplicit false

namespace Geo0702.Immersion.C0610

open Specs.Geo0702.Immersion.C0610

universe u v w

theorem local_existence : LocalExistence.{u,v,w} := by
  intro n k M _ S ι E _ _ _ B g C hC N c Q hd he
  by_cases hc : c = 0
  · subst c
    exact C0610FlatRealization.local_existence_flat g C hC N Q hd he
  · exact C0610QuadricRealization.local_existence_nonflat g C hC N Q hc hd he

theorem necessity : Necessity.{u,v,w} :=
  ⟨SpaceNecessity.induced_equations, SpaceNecessity.realized_equations⟩

theorem uniqueness : Uniqueness.{u,v,w} :=
  C0610MarkedCongruence.uniqueness.{u,v,w}

end Geo0702.Immersion.C0610
