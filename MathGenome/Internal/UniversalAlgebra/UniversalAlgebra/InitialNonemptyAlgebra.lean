import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.AbsoluteTermFreeProperty
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

universe s u

namespace UniversalAlgebra.NonemptyAlg

open CategoryTheory CategoryTheory.Limits

/-- Bundle the algebra of terms on the empty variable set with a nonemptiness witness. -/
def closedTermAlgebra (S : Signature.{s}) (h : Nonempty (Term S PEmpty.{u + 1})) :
    NonemptyAlg.{s, max s u} S :=
  ⟨⟨Term S PEmpty.{u + 1}, Term.algebra S PEmpty.{u + 1}⟩, h⟩

/-- Evaluation of closed terms is the unique morphism from the closed term algebra. -/
theorem closedTermAlgebra_isInitial (S : Signature.{s})
    (h : Nonempty (Term S PEmpty.{u + 1})) :
    Nonempty (IsInitial (closedTermAlgebra S h)) := by
  refine ⟨IsInitial.ofUniqueHom (fun A => Term.evalHom A.val.algebra PEmpty.elim) ?_⟩
  intro A f
  exact Term.hom_ext (fun x : PEmpty.{u + 1} => x.elim)

private theorem not_hasInitial_of_no_nullary (S : Signature.{s})
    (h : ¬ ∃ σ : S.Symbol, S.arity σ = 0) : ¬ HasInitial (NonemptyAlg.{s, u} S) := by
  intro hasInitial
  let projection : NonemptyAlg.{s, u} S :=
    ⟨{ Carrier := ULift.{u} Bool
       algebra.op := fun σ a => a ⟨0, Nat.pos_of_ne_zero (fun hz => h ⟨σ, hz⟩)⟩ },
      ⟨⟨false⟩⟩⟩
  let I : NonemptyAlg.{s, u} S := ⊥_ (NonemptyAlg.{s, u} S)
  let constant (b : Bool) : I ⟶ projection :=
    { toFun := fun _ => ULift.up b
      map_op' := fun _ _ => rfl }
  have equal : constant false = constant true := initialIsInitial.hom_ext _ _
  obtain ⟨a⟩ := I.property
  have : false = true := congrArg (fun f : I ⟶ projection => (f.toFun a).down) equal
  exact Bool.noConfusion this

/-- Nonempty algebras have an initial object exactly when there is a nullary symbol. -/
theorem hasInitial_iff_exists_nullary (S : Signature.{s}) :
    HasInitial (NonemptyAlg.{s, max s u} S) ↔ ∃ σ : S.Symbol, S.arity σ = 0 := by
  classical
  constructor
  · intro hasInitial
    by_contra h
    exact not_hasInitial_of_no_nullary S h hasInitial
  · intro h
    have hTerm : Nonempty (Term S PEmpty.{u + 1}) := Term.nonempty_iff.mpr (Or.inr h)
    obtain ⟨initial⟩ := closedTermAlgebra_isInitial S hTerm
    exact initial.hasInitial

end UniversalAlgebra.NonemptyAlg
