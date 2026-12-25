import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SphericalSides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SphericalPolar
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C05_02

set_option autoImplicit false

namespace JointGeometry.SphericalTrigonometry

open SphericalTriangle (Triangle angle sideLength)
open SphericalPolar (polar polar_sideLength polar_angle)

/-- Apply the side cosine law to the triangle of inward unit normals. -/
theorem angle_cosine_law (T : Triangle) (i : Fin 3) :
    Real.cos (angle T i) =
      -(Real.cos (angle T (i + 1)) * Real.cos (angle T (i + 2))) +
      Real.sin (angle T (i + 1)) * Real.sin (angle T (i + 2)) *
        Real.cos (sideLength T i) := by
  have h := SphericalSides.side_cosine_law (polar T) i
  simp only [polar_sideLength, polar_angle, Real.cos_pi_sub, Real.sin_pi_sub,
    mul_neg] at h
  linarith only [h]

theorem spherical_trigonometry :
    SphericalTrigonometrySpecs.Expected.spherical_trigonometryType :=
  ⟨SphericalSides.side_is_minor_arc, SphericalSides.side_cosine_law,
    angle_cosine_law, SphericalSides.sine_law, SphericalTriangle.polarVertex_isInwardNormal,
    polar_sideLength, polar_angle, SphericalPolar.polar_polar⟩

end JointGeometry.SphericalTrigonometry
