import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C01_07_Power
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_07
import Mathlib.Geometry.Euclidean.Angle.Sphere

open EuclideanGeometry

namespace JointGeometry.GEO03

theorem inscribedAngle : Specs.GEO03.InscribedAngle := by
  intro V P _ _ _ _ _ _ s A B X _ hXA hXB hA hB hX θ hθ
  have hdouble :
      Specs.GEO03.oangle A s.center B = (2 : ℤ) • Specs.GEO03.oangle A X B :=
    Sphere.oangle_center_eq_two_zsmul_oangle hA hX hB hXA hXB
  apply Real.Angle.two_zsmul_eq_iff.mp
  rw [Real.Angle.two_zsmul_coe_div_two, hθ, hdouble]

theorem inscribedAnglesAndCirclePower : Specs.GEO03.InscribedAnglesAndCirclePower :=
  ⟨inscribedAngle, signedIntersectionProduct, equalPowerLine⟩

end JointGeometry.GEO03
