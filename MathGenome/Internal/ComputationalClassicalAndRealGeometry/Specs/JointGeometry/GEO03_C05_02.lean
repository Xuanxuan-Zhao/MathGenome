import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalSides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalPolar

/-! Spherical polar triangles and trigonometry (GEO03-C05-02). -/
set_option autoImplicit false

namespace JointGeometry.SphericalTrigonometrySpecs.Expected

open SphericalTriangleSpecs
open SphericalPolarSpecs (polar)

/-- The angle cosine law at each vertex of the convex spherical triangle.
Indices run cyclically through A, B and C, with side lengths indexed by
the opposite vertex. -/
def angle_cosine_lawType : Prop :=
  ∀ (T : Triangle) (i : Fin 3),
    Real.cos (angle T i) =
      -(Real.cos (angle T (i + 1)) * Real.cos (angle T (i + 2))) +
      Real.sin (angle T (i + 1)) * Real.sin (angle T (i + 2)) *
        Real.cos (sideLength T i)

/-- The laws for the minor sides and interior angles, together with the
inward-normal construction and its complementary lengths and angles. -/
def spherical_trigonometryType : Prop :=
  SphericalSidesSpecs.Expected.side_is_minor_arcType ∧
  SphericalSidesSpecs.Expected.side_cosine_lawType ∧
  angle_cosine_lawType ∧
  SphericalSidesSpecs.Expected.sine_lawType ∧
  (∀ (T : Triangle) (i : Fin 3), IsInwardNormal T i ((polar T).vertex i)) ∧
  SphericalPolarSpecs.Expected.polar_sideLengthType ∧
  SphericalPolarSpecs.Expected.polar_angleType ∧
  SphericalPolarSpecs.Expected.polar_polarType

end JointGeometry.SphericalTrigonometrySpecs.Expected
