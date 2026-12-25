import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Frobenius
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Frobenius_Geometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Frobenius_LocalDegree

universe u

namespace JointGeometry.ShortWeierstrass.Frobenius

open Specs.JointGeometry.ShortWeierstrass.Frobenius
  (ExistsFrobenius FrobeniusDegree FrobeniusDifferential FixedPoints OneSubDegree)

theorem existsFrobenius : ExistsFrobenius.{u} :=
  Geometry.existsFrobenius

theorem frobeniusDegree : FrobeniusDegree.{u} := by
  intro k _ _ hchar E _ π hπ
  exact LocalDegree.degreeOfOriginChartAction hchar π (Geometry.originChartAction hchar π hπ)

theorem frobeniusDifferential : FrobeniusDifferential.{u} :=
  Geometry.frobeniusDifferential

theorem fixedPoints : FixedPoints.{u} :=
  Geometry.fixedPoints

theorem oneSubDegree : OneSubDegree.{u} :=
  Geometry.oneSubDegree

end JointGeometry.ShortWeierstrass.Frobenius
