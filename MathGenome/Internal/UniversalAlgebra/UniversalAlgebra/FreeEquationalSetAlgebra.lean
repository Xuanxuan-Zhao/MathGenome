import Mathlib.CategoryTheory.Adjunction.Basic
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.ContextualTermQuotient
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EquationalSetAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientFactorization

universe u

namespace UniversalAlgebra.EquationalSetAlgebra

open CategoryTheory

variable (S : Signature.{u}) (E : Set (ContextualIdentity S)) (X : Type u)

private theorem quotient_satisfies :
    (contextualCongruence S E X).quotientAlgebra.SatisfiesIdentities E := by
  intro e he a
  let θ := contextualCongruence S E X
  change e.2.1.eval θ.quotientAlgebra a = e.2.2.eval θ.quotientAlgebra a
  refine Quotient.induction_on_fintype_pi (S := fun _ => θ.toSetoid) a (fun b => ?_)
  change e.2.1.eval θ.quotientAlgebra (θ.quotientMap ∘ b) =
    e.2.2.eval θ.quotientAlgebra (θ.quotientMap ∘ b)
  rw [← θ.quotientMap.map_eval b, ← θ.quotientMap.map_eval b]
  exact Quotient.sound (contextualCongruence_of_instance S E X e he b)

/-- The free model has the contextual term quotient as its carrier. The
signature and sets are taken in the same universe. -/
def freeObject : EquationalSetAlgebra.{u, u} S E :=
  ofAlgebra (contextualCongruence S E X).quotientAlgebra (quotient_satisfies S E X)

/-- Insert a variable as the class of its variable term. -/
def freeGenerator : X → ContextualTerms S E X :=
  fun x => Quotient.mk (contextualCongruence S E X).toSetoid (Term.var x)

theorem freeObject_op_mk (σ : S.Symbol) (a : Fin (S.arity σ) → Term S X) :
    let mk := Quotient.mk (contextualCongruence S E X).toSetoid
    (freeObject S E X).algebra.op σ (fun i => mk (a i)) = mk (Term.app σ a) :=
  (contextualCongruence S E X).quotientAlgebra_op_mk σ a

variable {S E} in
private def evaluationHom (A : EquationalSetAlgebra.{u, u} S E) (a : X → A) :
    Hom (Term.algebra S X) A.algebra :=
  ⟨fun t => t.eval A.algebra a, fun _ _ => rfl⟩

private theorem contextualCongruence_le_evalKernel
    (A : EquationalSetAlgebra.{u, u} S E) (a : X → A) :
    contextualCongruence S E X ≤ (evaluationHom X A a).ker := by
  refine (contextualCongruence_le_iff S E X _).2 (fun e he b => ?_)
  change (e.2.1.subst b).eval A.algebra a = (e.2.2.subst b).eval A.algebra a
  rw [Term.eval_subst, Term.eval_subst]
  exact A.satisfies e he ((fun t => t.eval A.algebra a) ∘ b)

/-- Evaluate a term class in a model under the given variable assignment. -/
def freeLift (A : EquationalSetAlgebra.{u, u} S E) (a : X → A) :
    freeObject S E X ⟶ A :=
  (contextualCongruence S E X).quotientLift (evaluationHom X A a)
    (fun _ _ h => contextualCongruence_le_evalKernel S E X A a h)

@[simp]
theorem freeLift_mk (A : EquationalSetAlgebra.{u, u} S E) (a : X → A) (t : Term S X) :
    Hom.toFun (freeLift S E X A a) (Quotient.mk (contextualCongruence S E X).toSetoid t) =
      t.eval A.algebra a :=
  rfl

@[simp]
theorem freeLift_generator (A : EquationalSetAlgebra.{u, u} S E) (a : X → A) (x : X) :
    Hom.toFun (freeLift S E X A a) (freeGenerator S E X x) = a x :=
  rfl

private theorem free_hom_class (A : EquationalSetAlgebra.{u, u} S E)
    (f : freeObject S E X ⟶ A) (t : Term S X) :
    Hom.toFun f (Quotient.mk (contextualCongruence S E X).toSetoid t) =
      t.eval A.algebra (Hom.toFun f ∘ freeGenerator S E X) := by
  let h : Hom (Term.algebra S X) A.algebra :=
    Hom.comp f (contextualCongruence S E X).quotientMap
  calc
    h t = h (t.subst Term.variable) := congrArg h (Term.subst_variable t).symm
    _ = _ := h.map_eval Term.variable t

/-- A homomorphism out of the free model is determined by its generator values. -/
theorem free_hom_ext (A : EquationalSetAlgebra.{u, u} S E)
    (f g : freeObject S E X ⟶ A)
    (h : ∀ x, Hom.toFun f (freeGenerator S E X x) = Hom.toFun g (freeGenerator S E X x)) :
    f = g := by
  apply Hom.ext
  intro q
  refine Quotient.inductionOn q (fun t => ?_)
  change Hom.toFun f _ = Hom.toFun g _
  rw [free_hom_class S E X A f, free_hom_class S E X A g]
  exact congrArg (fun a => t.eval A.algebra a) (funext h)

/-- Every variable assignment extends to exactly one homomorphism from the free model. -/
theorem existsUnique_freeLift (A : EquationalSetAlgebra.{u, u} S E) (a : X → A) :
    ∃! f : freeObject S E X ⟶ A, ∀ x, Hom.toFun f (freeGenerator S E X x) = a x :=
  ⟨freeLift S E X A a, freeLift_generator S E X A a,
    fun f hf => free_hom_ext S E X A f _ (fun x => hf x)⟩

/-- The free model functor. Its action on maps renames the variable leaves. -/
def free : Type u ⥤ EquationalSetAlgebra.{u, u} S E where
  obj := freeObject S E
  map {X Y} f := freeLift S E X (freeObject S E Y) (freeGenerator S E Y ∘ f.hom.toFun)
  map_id X := free_hom_ext S E X _ _ _ (fun _ => rfl)
  map_comp _ _ := free_hom_ext S E _ _ _ _ (fun _ => rfl)

@[simp]
theorem free_map_mk (Y : Type u) (f : X ⟶ Y) (t : Term S X) :
    Hom.toFun ((free S E).map f) (Quotient.mk (contextualCongruence S E X).toSetoid t) =
      Quotient.mk (contextualCongruence S E Y).toSetoid (t.rename f.hom.toFun) := by
  let q := (contextualCongruence S E Y).quotientMap
  change t.eval (freeObject S E Y).algebra (freeGenerator S E Y ∘ f.hom.toFun) =
    q (t.eval (Term.algebra S Y) (Term.variable ∘ f.hom.toFun))
  exact (q.map_eval (Term.variable ∘ f.hom.toFun) t).symm

/-- Restriction to the generators is inverse to evaluation under an assignment. -/
def freeHomEquiv (A : EquationalSetAlgebra.{u, u} S E) :
    ((free S E).obj X ⟶ A) ≃ (X ⟶ (forget S E).obj A) where
  toFun f := TypeCat.ofHom (Hom.toFun f ∘ freeGenerator S E X)
  invFun a := freeLift S E X A a.hom.toFun
  left_inv f := free_hom_ext S E X A _ f (fun _ => rfl)
  right_inv a := by cases a; rfl

/-- The free–forgetful adjunction for the contextual presentation. -/
def freeAdjunction : free S E ⊣ forget S E :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv S E
      homEquiv_naturality_left_symm := fun _ _ =>
        free_hom_ext S E _ _ _ _ (fun _ => rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

theorem freeAdjunction_homEquiv (A : EquationalSetAlgebra.{u, u} S E) :
    (freeAdjunction S E).homEquiv X A = freeHomEquiv S E X A :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) A

@[simp]
theorem freeAdjunction_unit_apply (x : X) :
    ((freeAdjunction S E).unit.app X).hom.toFun x = freeGenerator S E X x :=
  rfl

@[simp]
theorem freeAdjunction_counit_mk (A : EquationalSetAlgebra.{u, u} S E)
    (t : Term S A.Carrier) :
    Hom.toFun ((freeAdjunction S E).counit.app A)
      (Quotient.mk (contextualCongruence S E A.Carrier).toSetoid t) =
      t.eval A.algebra id :=
  rfl

/-- The construction gives an empty model exactly when there are neither variables
nor nullary symbols. -/
theorem freeObject_isEmpty_iff :
    IsEmpty (freeObject S E X).Carrier ↔ IsEmpty X ∧ ∀ σ : S.Symbol, 0 < S.arity σ := by
  change IsEmpty (ContextualTerms S E X) ↔ _
  rw [← not_nonempty_iff, contextualTerms_nonempty_iff, not_or, not_nonempty_iff]
  simp only [not_exists, Nat.pos_iff_ne_zero]

end UniversalAlgebra.EquationalSetAlgebra
