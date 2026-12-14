import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0206
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialJacobi

set_option autoImplicit false

namespace Geo0701.C0206

universe u

theorem radialJacobiField : Specs.Geo0701.C0206.radialJacobiField.{u} :=
  P202.Geometry.ExponentialJacobi.radial_field

theorem endpointSpace : Specs.Geo0701.C0206.endpointSpace.{u} :=
  P202.Geometry.ExponentialJacobi.endpoint_space

theorem kernelEquivalence : Specs.Geo0701.C0206.kernelEquivalence.{u} :=
  P202.Geometry.ExponentialJacobi.kernel_equivalence

theorem finiteMultiplicity : Specs.Geo0701.C0206.finiteMultiplicity.{u} :=
  P202.Geometry.ExponentialJacobi.multiplicity_finite

theorem conjugacyIffSingular : Specs.Geo0701.C0206.conjugacyIffSingular.{u} :=
  P202.Geometry.ExponentialJacobi.conjugacy_singularity

theorem normalOfTwoZeros : Specs.Geo0701.C0206.normalOfTwoZeros.{u} :=
  P202.Geometry.ExponentialJacobi.two_zeros_normal

end Geo0701.C0206
