import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence

namespace JointGeometry

universe u v

/-- Affine directions are the classes of lines under the affine parallel relation. -/
def AffinePlane.Direction (A : AffinePlane.{u, v}) : Type v :=
  Quot A.toIncidenceStructure.Parallel

def AffinePlane.direction (A : AffinePlane.{u, v}) (l : A.Line) : A.Direction :=
  Quot.mk A.toIncidenceStructure.Parallel l

namespace AffineDirectionsSpec

def parallelEquivalence : Prop :=
  ∀ A : AffinePlane.{u, v}, Equivalence A.toIncidenceStructure.Parallel

def directionEquality : Prop :=
  ∀ (A : AffinePlane.{u, v}) (l m : A.Line),
    A.direction l = A.direction m ↔ A.toIncidenceStructure.Parallel l m

def parallelThroughPoint : Prop :=
  ∀ (A : AffinePlane.{u, v}) (l : A.Line) (p : A.Point),
    ∃! m : A.Line, A.Incident p m ∧ A.toIncidenceStructure.Parallel m l

def directionThroughPoint : Prop :=
  ∀ (A : AffinePlane.{u, v}) (d : A.Direction) (p : A.Point),
    ∃! m : A.Line, A.Incident p m ∧ A.direction m = d

def twoPointsOnLine : Prop :=
  ∀ (A : AffinePlane.{u, v}) (l : A.Line),
    ∃ p q : A.Point, p ≠ q ∧ A.Incident p l ∧ A.Incident q l

def meetOfNonparallel : Prop :=
  ∀ (A : AffinePlane.{u, v}) {l m : A.Line}, ¬ A.toIncidenceStructure.Parallel l m →
    ∃! p : A.Point, A.Incident p l ∧ A.Incident p m

def transversalIndexing : Prop :=
  ∀ (A : AffinePlane.{u, v}) (d : A.Direction) (t : A.Line), A.direction t ≠ d →
    ∃ e : {p : A.Point // A.Incident p t} ≃ {l : A.Line // A.direction l = d},
      ∀ p, A.Incident p.val (e p).val

end AffineDirectionsSpec
end JointGeometry
