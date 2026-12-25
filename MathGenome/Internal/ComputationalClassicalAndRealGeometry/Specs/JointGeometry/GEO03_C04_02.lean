import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02_Complete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02_Delete

namespace JointGeometry.CompletionDeletionSpec

universe u v

/-- Completion is projective. Deleting its new line recovers the affine
incidence structure via the original points and extended lines. -/
def completionThenDeletion : Prop :=
  ∀ A : AffinePlane.{u, v},
    let I := CompletionSpec.incidenceValue A
    ∃ P : ProjectivePlane.{max u v, v}, P.toIncidenceStructure = I ∧
      ∃ e : IncidenceIso A.toIncidenceStructure (I.deleteLine none),
        (∀ p : A.Point, (e.pointEquiv p).val = Sum.inl p) ∧
        (∀ l : A.Line, (e.lineEquiv l).val = some l)

/-- Deletion supplies affine axioms on the restricted incidence structure.
Its completion recovers the original projective plane with the deleted line
as the line at infinity and each parallel class as its point on that line. -/
def deletionThenCompletion : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line),
    let I := P.toIncidenceStructure.deleteLine H
    ∃ (hj : I.HasUniqueJoins) (hp : I.HasUniqueParallels)
      (ht : ∃ a b c : I.Point, I.Triangle a b c),
      let A : AffinePlane.{u, v} := ⟨I, hj, hp, ht⟩
      ∃ e : IncidenceIso (CompletionSpec.incidenceValue A) P.toIncidenceStructure,
        (∀ p : I.Point, e.pointEquiv (Sum.inl p) = p.val) ∧
        (∀ l : I.Line, e.lineEquiv (some l) = l.val) ∧
        e.lineEquiv none = H ∧
        (∀ l : I.Line, e.pointEquiv (Sum.inr (A.direction l)) =
          (DeletionSpec.intersectionValue P H l).val)

end JointGeometry.CompletionDeletionSpec
