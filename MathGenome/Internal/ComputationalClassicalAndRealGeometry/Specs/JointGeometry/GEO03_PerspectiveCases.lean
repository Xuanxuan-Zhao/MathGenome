import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations

namespace JointGeometry

universe u v

namespace DesarguesConfiguration

variable {P : ProjectivePlane.{u, v}}

/-- Membership in the six listed vertices, allowing coincidences. -/
abbrev IsVertex (C : DesarguesConfiguration P) (x : P.Point) : Prop :=
  x = C.a₁ ∨ x = C.a₂ ∨ x = C.a₃ ∨ x = C.b₁ ∨ x = C.b₂ ∨ x = C.b₃

end DesarguesConfiguration

namespace PerspectiveCasesSpec

def collinearOfCenterIsVertex : Prop :=
  ∀ {P : ProjectivePlane.{u, v}} (C : DesarguesConfiguration P) {o : P.Point},
    C.PerspectiveFrom o → C.IsVertex o →
    P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23

def raysPairwiseDistinct : Prop :=
  ∀ {P : ProjectivePlane.{u, v}} (C : DesarguesConfiguration P),
    P.join C.distinct₁ ≠ P.join C.distinct₂ ∧
    P.join C.distinct₁ ≠ P.join C.distinct₃ ∧
    P.join C.distinct₂ ≠ P.join C.distinct₃

/-- Distinctness within each triple is already part of the configuration. -/
def crossVerticesDistinct : Prop :=
  ∀ {P : ProjectivePlane.{u, v}} (C : DesarguesConfiguration P) {o : P.Point},
    C.PerspectiveFrom o → ¬ C.IsVertex o →
    (C.a₁ ≠ C.b₁ ∧ C.a₁ ≠ C.b₂ ∧ C.a₁ ≠ C.b₃) ∧
    (C.a₂ ≠ C.b₁ ∧ C.a₂ ≠ C.b₂ ∧ C.a₂ ≠ C.b₃) ∧
    (C.a₃ ≠ C.b₁ ∧ C.a₃ ≠ C.b₂ ∧ C.a₃ ≠ C.b₃)

def centerOffSides : Prop :=
  ∀ {P : ProjectivePlane.{u, v}} (C : DesarguesConfiguration P) {o : P.Point},
    C.PerspectiveFrom o → ¬ C.IsVertex o →
    (¬ P.Incident o (P.join C.triangleA.1) ∧
     ¬ P.Incident o (P.join C.triangleA.2.1) ∧
     ¬ P.Incident o (P.join C.triangleA.2.2.1)) ∧
    (¬ P.Incident o (P.join C.triangleB.1) ∧
     ¬ P.Incident o (P.join C.triangleB.2.1) ∧
     ¬ P.Incident o (P.join C.triangleB.2.2.1))

def sideMeetsOffVertices : Prop :=
  ∀ {P : ProjectivePlane.{u, v}} (C : DesarguesConfiguration P) {o : P.Point},
    C.PerspectiveFrom o → ¬ C.IsVertex o →
    ¬ C.IsVertex C.sideMeet12 ∧ ¬ C.IsVertex C.sideMeet13 ∧ ¬ C.IsVertex C.sideMeet23

end PerspectiveCasesSpec
end JointGeometry
