import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PerspectiveCases

namespace JointGeometry.MissingIncidencesSpec

universe u v

/-- The two absent incidences case of the synthetic Pappus to Desargues proof. -/
def collinear : Prop :=
  ∀ {P : ProjectivePlane.{u, v}} (C : DesarguesConfiguration P)
    {o : P.Point},
    ConfigurationSpec.pappianValue P →
    C.PerspectiveFrom o →
    ¬ C.IsVertex o →
    ¬ P.Incident C.a₁ (P.join C.triangleB.2.2.1) →
    ¬ P.Incident C.b₃ (P.join C.triangleA.1) →
    P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23

end JointGeometry.MissingIncidencesSpec
