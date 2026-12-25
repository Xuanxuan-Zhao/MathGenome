import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_02_Complete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_02_Delete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum

namespace JointGeometry

universe u v

namespace AffinePlane

variable (A : AffinePlane.{u, v})

/-- The ordinary points and extended lines identify the original plane with
the deletion of the line at infinity. -/
def completionDeletionIso :
    IncidenceIso A.toIncidenceStructure (A.completion.deleteLine none) where
  pointEquiv :=
    { toFun := fun p => ⟨Sum.inl p, id⟩
      invFun := fun p =>
        match p with
        | ⟨Sum.inl a, _⟩ => a
        | ⟨Sum.inr _, h⟩ => (h trivial).elim
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a | d, h⟩
        · rfl
        · exact (h trivial).elim }
  lineEquiv :=
    { toFun := fun l => ⟨some l, Option.some_ne_none _⟩
      invFun := fun l =>
        match l with
        | ⟨some m, _⟩ => m
        | ⟨none, h⟩ => (h rfl).elim
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨(_ | l), h⟩
        · exact (h rfl).elim
        · rfl }
  incident_iff := fun _ _ => Iff.rfl

theorem completion_then_deletion : CompletionDeletionSpec.completionThenDeletion.{u, v} :=
  fun A => ⟨A.completion, rfl, A.completionDeletionIso, fun _ => rfl, fun _ => rfl⟩

end AffinePlane

namespace ProjectivePlane

variable (P : ProjectivePlane.{u, v}) (H : P.Line)

/-- The completion returns the surviving points and lines to their originals,
and sends each direction to its intersection with the deleted line. -/
noncomputable def deletionCompletionIso :
    IncidenceIso (P.deleteLineAffine H).completion.toIncidenceStructure
      P.toIncidenceStructure := by
  classical
  let pointEquiv :=
    ((Equiv.refl (P.deleteLine H).Point).sumCongr (P.deletedParallelClassesEquiv H)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun p => P.Incident p H)))
  refine ⟨pointEquiv, Equiv.optionSubtypeNe H, ?_⟩
  rintro (p | d) (_ | l)
  · exact ⟨p.property, False.elim⟩
  · exact Iff.rfl
  · exact ⟨fun _ => trivial, fun _ => (P.deletedParallelClassesEquiv H d).property⟩
  · change P.Incident (P.deletedParallelClassesEquiv H d).val l.val ↔
      (P.deleteLineAffine H).direction l = d
    rw [← (P.deletedLineIntersection_eq_iff H l (P.deletedParallelClassesEquiv H d)),
      ← P.deletedParallelClassesEquiv_mk H l]
    exact (P.deletedParallelClassesEquiv H).injective.eq_iff

theorem deletion_then_completion : CompletionDeletionSpec.deletionThenCompletion.{u, v} := by
  intro P H
  let A := P.deleteLineAffine H
  refine ⟨A.unique_join, A.unique_parallel, A.exists_triangle, P.deletionCompletionIso H,
    fun _ => rfl, fun _ => rfl, rfl, ?_⟩
  intro l
  change (P.deletedParallelClassesEquiv H (Quot.mk _ l)).val =
    (DeletionSpec.intersectionValue P H l).val
  exact congrArg Subtype.val (P.deletedParallelClassesEquiv_mk H l)

end ProjectivePlane
end JointGeometry
