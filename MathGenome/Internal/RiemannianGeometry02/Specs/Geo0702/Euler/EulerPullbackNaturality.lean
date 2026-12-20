import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.PfaffianAlgebra

namespace Specs.Geo0702.Euler.EulerPullbackNaturality

universe u v

/-- Pullback of a characterized Euler form along an arbitrary smooth map,
with the induced metric and orientation on the actual pullback bundle. -/
abbrev naturalEulerType : Prop :=
  Specs.Geo0702.Euler.PfaffianAlgebra.naturalEulerType.{u,v}

end Specs.Geo0702.Euler.EulerPullbackNaturality
