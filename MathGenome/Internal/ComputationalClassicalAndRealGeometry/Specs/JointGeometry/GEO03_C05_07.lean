import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_HyperbolicSides

/-! GEO03-C05-07 gives the trigonometric laws of a finite hyperbolic triangle. -/

set_option autoImplicit false

namespace JointGeometry.HyperbolicTriangleSpecs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.LeviCivitaData P202.MetricData P202.ModelPolarData
open SpaceFormSpecs
open HyperbolicSideSpecs (angle)
open Real (cosh sinh cos sin)

/-- The cyclic side and angle cosine laws and the sine law in the upper
unit hyperboloid. The angle at each vertex is measured between the outgoing
unit radial directions in the Lorentz tangent metric. -/
def trigonometric_lawsType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    {g : RiemannianMetric S} {conn : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g conn →
    ∀ p q r : Hyperboloid 2,
      (¬ ∃ L : Set (Hyperboloid 2), IsGeodesicLine g conn L ∧ p ∈ L ∧ q ∈ L ∧ r ∈ L) →
      let a := lengthDistance g q r
      let b := lengthDistance g r p
      let c := lengthDistance g p q
      let A := angle p q r
      let B := angle q r p
      let C := angle r p q
      (cosh a = cosh b * cosh c - sinh b * sinh c * cos A) ∧
      (cosh b = cosh c * cosh a - sinh c * sinh a * cos B) ∧
      (cosh c = cosh a * cosh b - sinh a * sinh b * cos C) ∧
      (cos A = -cos B * cos C + sin B * sin C * cosh a) ∧
      (cos B = -cos C * cos A + sin C * sin A * cosh b) ∧
      (cos C = -cos A * cos B + sin A * sin B * cosh c) ∧
      (sin A / sinh a = sin B / sinh b) ∧
      (sin B / sinh b = sin C / sinh c)

end JointGeometry.HyperbolicTriangleSpecs
