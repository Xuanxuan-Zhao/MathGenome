import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.ProjectionInterpretation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.FiniteProjectionAssignments
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace TopicsUA.Tame

open UniversalAlgebra Filter

universe s w

/-- TC11. Compactness of the finite coordinate choices gives a simultaneous
interpretation. This argument works for any class with no Taylor term. -/
theorem projectionInterpretation {S : Signature.{s}} (K : SetAlgClass.{s, w} S)
    (_hVariety : K.IsVariety) (_hLocallyFinite : K.IsLocallyFinite)
    (noTaylor : ¬ ∃ (n : Nat) (t : Term S (Fin n)), IsTaylorTermIn K t) :
    ∃ pick : ProjectionAssignment K,
      (∀ (n : Nat) (i : Fin n), pick n (idempotentProjection K i) = i) ∧
      ∀ e : ContextualIdentity (idempotentTermSignature K),
        ValidIdempotentIdentity K e →
        (projectionAlgebra K pick).SatisfiesContextualIdentity e := by
  classical
  let ValidEquation := {e : ContextualIdentity (idempotentTermSignature K) //
    ValidIdempotentIdentity K e}
  have finite (E : Finset ValidEquation) :=
    finiteProjectionAssignments K noTaylor (E.image Subtype.val) (by
      intro e he
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
      exact e'.property)
  let assignment (E : Finset ValidEquation) := Classical.choose (finite E)
  have assignment_spec (E : Finset ValidEquation) := Classical.choose_spec (finite E)
  let U := Ultrafilter.of (atTop : Filter (Finset ValidEquation))
  have eventually_contains (e : ValidEquation) : ∀ᶠ E in U.toFilter, e ∈ E :=
    (eventually_finset_mem_atTop e).filter_mono (Ultrafilter.of_le _)

  -- Each coordinate takes values in a finite set and so is constant on a member of U.
  have exists_coordinate (n : Nat) (c : IdempotentTermClass K n) :
      ∃ i : Fin n, ∀ᶠ E in U.toFilter, assignment E n c = i :=
    U.eventually_exists_iff.mp (Eventually.of_forall fun E => ⟨assignment E n c, rfl⟩)
  let pick : ProjectionAssignment K := fun n c => Classical.choose (exists_coordinate n c)
  have eventually_coordinate (n : Nat) (c : IdempotentTermClass K n) :
      ∀ᶠ E in U.toFilter, assignment E n c = pick n c :=
    Classical.choose_spec (exists_coordinate n c)

  -- At an operation node, eventually the same child is selected in both evaluations.
  have eventually_eval {n : Nat} (t : Term (idempotentTermSignature K) (Fin n))
      (a : Fin n → Bool) :
      ∀ᶠ E in U.toFilter,
        t.eval (projectionAlgebra K (assignment E)) a = t.eval (projectionAlgebra K pick) a := by
    induction t with
    | var => exact Eventually.of_forall fun _ => rfl
    | app σ children ih =>
        exact ((eventually_coordinate σ.1 σ.2).and (ih (pick σ.1 σ.2))).mono
          fun E ⟨hcoordinate, hchild⟩ => by
            change (children (assignment E σ.1 σ.2)).eval _ a =
              (children (pick σ.1 σ.2)).eval _ a
            rw [hcoordinate]
            exact hchild

  refine ⟨pick, ?_, ?_⟩
  · intro n i
    obtain ⟨E, hE⟩ := (eventually_coordinate n (idempotentProjection K i)).exists
    exact hE.symm.trans ((assignment_spec E).1 n i)
  · intro e he a
    obtain ⟨E, hmem, hleft, hright⟩ := ((eventually_contains ⟨e, he⟩).and
      ((eventually_eval e.2.1 a).and (eventually_eval e.2.2 a))).exists
    have hE := (assignment_spec E).2 e (Finset.mem_image.mpr ⟨⟨e, he⟩, hmem, rfl⟩) a
    exact hleft.symm.trans (hE.trans hright)

end TopicsUA.Tame
