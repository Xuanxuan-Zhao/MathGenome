import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0202
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SectionalRecovery
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi

/-! GEO-07, Theorem C02.02: recovery and contraction of curvature. -/

set_option autoImplicit false

namespace Geo0701.C0202

open P202.Geometry

universe u

theorem sectionalRecovery : Specs.C0202.sectionalRecoveryType.{u} :=
  SectionalRecovery.recovery

theorem sectionalBasisIndependent : Specs.C0202.sectionalBasisIndependentType.{u} :=
  CurvatureAlgebra.sectional_basis_independent

theorem orthonormalContractions : Specs.C0202.orthonormalContractionsType.{u} :=
  RicciScalarBianchi.orthonormal_contractions

theorem contractionFrameIndependence : Specs.C0202.contractionFrameIndependenceType.{u} :=
  RicciScalarBianchi.frame_independence

theorem ricciSymmetric : Specs.C0202.ricciSymmetricType.{u} :=
  RicciScalarBianchi.ricci_symmetric

theorem contractedBianchi : Specs.C0202.contractedBianchiType.{u} :=
  RicciScalarBianchi.contracted_bianchi

theorem contractedBianchiCoordinates : Specs.C0202.contractedBianchiCoordinatesType.{u} :=
  RicciScalarBianchi.contracted_bianchi_coordinates

end Geo0701.C0202
