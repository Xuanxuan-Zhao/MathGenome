import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PerspectiveCases

namespace JointGeometry.CircumscribedSpec

universe u v

/-- The case of GEO03-C04-A01 where each vertex of the first triangle
lies on the opposite side of the second triangle. -/
def collinearSideMeets : Prop :=
  ∀ {P : ProjectivePlane.{u, v}}, ConfigurationSpec.pappianValue P →
    ∀ (C : DesarguesConfiguration P) {o : P.Point},
      C.PerspectiveFrom o → ¬ C.IsVertex o →
      P.Incident C.a₁ (P.join C.triangleB.2.2.1) →
      P.Incident C.a₂ (P.join C.triangleB.2.1) →
      P.Incident C.a₃ (P.join C.triangleB.1) →
      P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23

end JointGeometry.CircumscribedSpec
