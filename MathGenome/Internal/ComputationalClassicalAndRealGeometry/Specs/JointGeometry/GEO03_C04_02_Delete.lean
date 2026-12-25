import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence

namespace JointGeometry

universe u v

/-- Parallel classes of the lines that remain after deleting the projective line. -/
def ProjectivePlane.DeletedParallelClasses (P : ProjectivePlane.{u, v}) (H : P.Line) :=
  Quot (P.toIncidenceStructure.deleteLine H).Parallel

namespace DeletionSpec

set_option linter.checkUnivs false in
def intersectionType :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line),
    (P.toIncidenceStructure.deleteLine H).Line → {p : P.Point // P.Incident p H}

/-- Each surviving line determines its unique point on the deleted line. -/
noncomputable def intersectionValue : intersectionType.{u, v} := fun P H l =>
  let h : l.val ≠ H := l.property
  ⟨P.meet h, (Classical.choose_spec (P.unique_meet h)).1.2⟩

def twoSurvivingPoints : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (l : (P.toIncidenceStructure.deleteLine H).Line),
    ∃ a b : (P.toIncidenceStructure.deleteLine H).Point, a ≠ b ∧
      (P.toIncidenceStructure.deleteLine H).Incident a l ∧
      (P.toIncidenceStructure.deleteLine H).Incident b l

def affineDeletion : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line),
    ∃ A : AffinePlane.{u, v}, A.toIncidenceStructure = P.toIncidenceStructure.deleteLine H

def parallelIffSameIntersection : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (l m : (P.toIncidenceStructure.deleteLine H).Line),
    (P.toIncidenceStructure.deleteLine H).Parallel l m ↔
      intersectionValue P H l = intersectionValue P H m

def parallelIffMeetOnDeletedLine : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (l m : (P.toIncidenceStructure.deleteLine H).Line)
      (h : l.val ≠ m.val),
    (P.toIncidenceStructure.deleteLine H).Parallel l m ↔ P.Incident (P.meet h) H

def intersectionSurjective : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line),
    Function.Surjective (intersectionValue P H)

def parallelClassEquivalence : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line),
    ∃ e : P.DeletedParallelClasses H ≃ {p : P.Point // P.Incident p H},
      ∀ l : (P.toIncidenceStructure.deleteLine H).Line,
        e (Quot.mk (P.toIncidenceStructure.deleteLine H).Parallel l) = intersectionValue P H l

end DeletionSpec
end JointGeometry
