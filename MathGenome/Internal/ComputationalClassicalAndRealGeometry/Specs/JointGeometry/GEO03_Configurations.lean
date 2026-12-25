import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence

/-! The incidence configurations for Desargues and Pappus in GEO-03, Chapter 4. -/

namespace JointGeometry

universe u v

/-- The hypotheses shared by the forward and converse Desargues statements. -/
structure DesarguesConfiguration (P : ProjectivePlane.{u, v}) where
  a₁ : P.Point
  a₂ : P.Point
  a₃ : P.Point
  b₁ : P.Point
  b₂ : P.Point
  b₃ : P.Point
  triangleA : P.toIncidenceStructure.Triangle a₁ a₂ a₃
  triangleB : P.toIncidenceStructure.Triangle b₁ b₂ b₃
  distinct₁ : a₁ ≠ b₁
  distinct₂ : a₂ ≠ b₂
  distinct₃ : a₃ ≠ b₃
  sides12_ne : P.join triangleA.1 ≠ P.join triangleB.1
  sides13_ne : P.join triangleA.2.1 ≠ P.join triangleB.2.1
  sides23_ne : P.join triangleA.2.2.1 ≠ P.join triangleB.2.2.1

namespace DesarguesConfiguration

variable {P : ProjectivePlane.{u, v}} (C : DesarguesConfiguration P)

/-- The given point is on every join of corresponding vertices. -/
def PerspectiveFrom (o : P.Point) : Prop :=
  P.Incident o (P.join C.distinct₁) ∧
    P.Incident o (P.join C.distinct₂) ∧
    P.Incident o (P.join C.distinct₃)

noncomputable def sideMeet12 : P.Point := P.meet C.sides12_ne
noncomputable def sideMeet13 : P.Point := P.meet C.sides13_ne
noncomputable def sideMeet23 : P.Point := P.meet C.sides23_ne

end DesarguesConfiguration

/-- The two ordered triples are indexed by `0, 1, 2` in the order of the paper's
subscripts `1, 2, 3`. Injectivity on each triple and cross-distinctness together
express pairwise distinctness of the six points. -/
structure PappusConfiguration (P : ProjectivePlane.{u, v}) where
  a : Fin 3 → P.Point
  b : Fin 3 → P.Point
  injectiveA : Function.Injective a
  injectiveB : Function.Injective b
  distinctAB : ∀ i j, a i ≠ b j
  supportA : P.Line
  supportB : P.Line
  supports_ne : supportA ≠ supportB
  onSupportA : ∀ i, P.Incident (a i) supportA
  onSupportB : ∀ i, P.Incident (b i) supportB
  crossLines12_ne : P.join (distinctAB 0 1) ≠ P.join (distinctAB 1 0)
  crossLines13_ne : P.join (distinctAB 0 2) ≠ P.join (distinctAB 2 0)
  crossLines23_ne : P.join (distinctAB 1 2) ≠ P.join (distinctAB 2 1)

namespace PappusConfiguration

variable {P : ProjectivePlane.{u, v}} (C : PappusConfiguration P)

noncomputable def crossMeet12 : P.Point := P.meet C.crossLines12_ne
noncomputable def crossMeet13 : P.Point := P.meet C.crossLines13_ne
noncomputable def crossMeet23 : P.Point := P.meet C.crossLines23_ne

end PappusConfiguration

namespace ConfigurationSpec

set_option linter.checkUnivs false

def planePropertyType := ProjectivePlane.{u, v} → Prop

def desarguesianValue : planePropertyType.{u, v} := fun P =>
  ∀ C : DesarguesConfiguration P,
    (∃ o : P.Point, C.PerspectiveFrom o) →
      P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23

def pappianValue : planePropertyType.{u, v} := fun P =>
  ∀ C : PappusConfiguration P,
    P.toIncidenceStructure.Collinear C.crossMeet12 C.crossMeet13 C.crossMeet23

def converseHypothesesType :=
  {P : ProjectivePlane.{u, v}} → DesarguesConfiguration P → Prop

def converseHypothesesValue : converseHypothesesType.{u, v} := fun {P} C =>
  C.sideMeet12 ≠ C.sideMeet13 ∧ C.sideMeet12 ≠ C.sideMeet23 ∧
    C.sideMeet13 ≠ C.sideMeet23 ∧
    ∃ axis : P.Line,
      P.Incident C.sideMeet12 axis ∧ P.Incident C.sideMeet13 axis ∧
      P.Incident C.sideMeet23 axis ∧
      axis ≠ P.join C.triangleA.1 ∧ axis ≠ P.join C.triangleA.2.1 ∧
      axis ≠ P.join C.triangleA.2.2.1 ∧
      axis ≠ P.join C.triangleB.1 ∧ axis ≠ P.join C.triangleB.2.1 ∧
      axis ≠ P.join C.triangleB.2.2.1

end ConfigurationSpec
end JointGeometry
