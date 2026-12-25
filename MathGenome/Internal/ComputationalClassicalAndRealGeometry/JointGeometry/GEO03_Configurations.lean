import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations

namespace JointGeometry

universe u v

/-- Perspective triangles have collinear intersections of corresponding sides. -/
def ProjectivePlane.Desarguesian (P : ProjectivePlane.{u, v}) : Prop :=
  ∀ C : DesarguesConfiguration P,
    (∃ o : P.Point, C.PerspectiveFrom o) →
      P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23

/-- The three cross-intersections in every six-point Pappus configuration are collinear. -/
def ProjectivePlane.Pappian (P : ProjectivePlane.{u, v}) : Prop :=
  ∀ C : PappusConfiguration P,
    P.toIncidenceStructure.Collinear C.crossMeet12 C.crossMeet13 C.crossMeet23

/-- The side intersections are distinct and their common line differs from each
of the six triangle sides. -/
def DesarguesConfiguration.ConverseHypotheses {P : ProjectivePlane.{u, v}}
    (C : DesarguesConfiguration P) : Prop :=
  C.sideMeet12 ≠ C.sideMeet13 ∧ C.sideMeet12 ≠ C.sideMeet23 ∧
    C.sideMeet13 ≠ C.sideMeet23 ∧
    ∃ axis : P.Line,
      P.Incident C.sideMeet12 axis ∧ P.Incident C.sideMeet13 axis ∧
      P.Incident C.sideMeet23 axis ∧
      axis ≠ P.join C.triangleA.1 ∧ axis ≠ P.join C.triangleA.2.1 ∧
      axis ≠ P.join C.triangleA.2.2.1 ∧
      axis ≠ P.join C.triangleB.1 ∧ axis ≠ P.join C.triangleB.2.1 ∧
      axis ≠ P.join C.triangleB.2.2.1

end JointGeometry
