import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.ContextualTermQuotient
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.EquationalSetAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientFactorization
import Mathlib.CategoryTheory.Adjunction.Basic

universe u x v w

namespace UniversalAlgebra.FreeEquationalSetAlgebraSpec

open CategoryTheory
open ContextualTermQuotientSpec (Equation congruenceValue termsValue)
open EquationalSetAlgebraSpec (objectValue forgetValue)
open QuotientAlgebraSpec (quotientAlgebraValue quotientMapValue)
open TermSyntaxSpec (evalValue)

local instance (S : Signature.{u}) (E : Set (Equation S)) :
    Category (objectValue.{u, u} S E) :=
  EquationalSetAlgebraSpec.categoryValue S E

variable (S : Signature.{u}) (E : Set (Equation S)) (X : Type u)

private def evalHom {S : Signature.{u}} {Y : Type x} {A : Type v}
    (M : Algebra S A) (a : Y → A) :
    Hom (AbsoluteTermAlgebraSpec.algebraValue S Y) M :=
  ⟨evalValue M a, fun _ _ => rfl⟩

private theorem map_eval {S : Signature.{u}} {Y : Type x} {A : Type v} {B : Type w}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N) (a : Y → A) (t : Term S Y) :
    h.toFun (evalValue M a t) = evalValue N (h.toFun ∘ a) t := by
  induction t with
  | var _ => rfl
  | app σ children ih =>
    change h.toFun (M.op σ (fun i => evalValue M a (children i))) =
      N.op σ (fun i => evalValue N (h.toFun ∘ a) (children i))
    rw [h.map_op' σ]
    exact congrArg (N.op σ) (funext ih)

private theorem quotient_satisfies :
    IdentitySemanticsSpec.satisfiesIdentitiesValue
      (quotientAlgebraValue (congruenceValue S E X)) E := by
  intro e he a
  let θ := congruenceValue S E X
  let q := quotientMapValue θ
  change evalValue (quotientAlgebraValue θ) a e.2.1 =
    evalValue (quotientAlgebraValue θ) a e.2.2
  refine Quotient.induction_on_fintype_pi (S := fun _ => θ.toSetoid) a (fun b => ?_)
  change evalValue (quotientAlgebraValue θ) (q.toFun ∘ b) e.2.1 =
    evalValue (quotientAlgebraValue θ) (q.toFun ∘ b) e.2.2
  rw [← map_eval q b, ← map_eval q b]
  apply Quotient.sound
  intro φ hφ
  exact hφ ⟨e, he, b, rfl, rfl⟩

def FreeObjectType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)), Type u → objectValue.{u, u} S E

def freeObjectValue (S : Signature.{u}) (E : Set (Equation S)) (X : Type u) :
    objectValue.{u, u} S E :=
  EquationalSetAlgebraSpec.ofAlgebraValue (quotientAlgebraValue (congruenceValue S E X))
    (quotient_satisfies S E X)

def GeneratorType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u), X → termsValue S E X

def generatorValue : GeneratorType.{u} := fun S E X x =>
  Quotient.mk (congruenceValue S E X).toSetoid (Term.var x)

private theorem eval_respects {A : objectValue.{u, u} S E} (a : X → A.val.Carrier)
    (p q : Term S X) (hpq : congruenceValue S E X p q) :
    evalValue A.val.algebra a p = evalValue A.val.algebra a q := by
  refine hpq (KernelSpec.kernelValue (evalHom A.val.algebra a)) ?_
  rintro _ _ ⟨e, he, b, rfl, rfl⟩
  let h := evalHom A.val.algebra a
  change h.toFun (evalValue (AbsoluteTermAlgebraSpec.algebraValue S X) b e.2.1) =
    h.toFun (evalValue (AbsoluteTermAlgebraSpec.algebraValue S X) b e.2.2)
  rw [map_eval h b, map_eval h b]
  exact A.property e he (h.toFun ∘ b)

def LiftType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u)
    (A : objectValue.{u, u} S E), (X → A.val.Carrier) → (freeObjectValue S E X ⟶ A)

def liftValue : LiftType.{u} := fun S E X A a =>
  QuotientFactorizationSpec.quotientLiftValue (congruenceValue S E X)
    (evalHom A.val.algebra a) (eval_respects S E X a)

private theorem hom_on_class {A : objectValue.{u, u} S E}
    (f : freeObjectValue S E X ⟶ A) (t : Term S X) :
    Hom.toFun f (Quotient.mk (congruenceValue S E X).toSetoid t) =
      evalValue A.val.algebra (Hom.toFun f ∘ generatorValue S E X) t := by
  let q := quotientMapValue (congruenceValue S E X)
  have ht : evalValue (AbsoluteTermAlgebraSpec.algebraValue S X) Term.var t = t := by
    induction t with
    | var _ => rfl
    | app σ children ih =>
      exact congrArg (Term.app σ) (funext ih)
  let h := HomomorphismSpec.compValue f q
  change h.toFun t = _
  calc
    h.toFun t = h.toFun (evalValue (AbsoluteTermAlgebraSpec.algebraValue S X) Term.var t) :=
      congrArg h.toFun ht.symm
    _ = _ := map_eval h Term.var t

private theorem hom_ext {A : objectValue.{u, u} S E} {f g : freeObjectValue S E X ⟶ A}
    (h : ∀ x, Hom.toFun f (generatorValue S E X x) = Hom.toFun g (generatorValue S E X x)) :
    f = g := by
  apply DFunLike.coe_injective (F := Hom _ _)
  funext q
  refine Quotient.inductionOn q (fun t => ?_)
  change Hom.toFun f _ = Hom.toFun g _
  rw [hom_on_class S E X f, hom_on_class S E X g]
  exact congrArg (fun a => evalValue A.val.algebra a t) (funext h)

def FreeFunctorType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)), Type u ⥤ objectValue.{u, u} S E

def freeFunctorValue : FreeFunctorType.{u} := fun S E =>
  { obj := freeObjectValue S E
    map := fun {X Y} f => liftValue S E X (freeObjectValue S E Y)
      (generatorValue S E Y ∘ f.hom.toFun)
    map_id := fun X => hom_ext S E X (fun _ => rfl)
    map_comp := fun _ _ => hom_ext S E _ (fun _ => rfl) }

def HomEquivType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u) (A : objectValue.{u, u} S E),
    ((freeFunctorValue S E).obj X ⟶ A) ≃ (X ⟶ (forgetValue S E).obj A)

def homEquivValue : HomEquivType.{u} := fun S E X A =>
  { toFun := fun f => TypeCat.ofHom (Hom.toFun f ∘ generatorValue S E X)
    invFun := fun a => liftValue S E X A a.hom.toFun
    left_inv := fun f => hom_ext S E X (fun _ => rfl)
    right_inv := fun a => by cases a; rfl }

def AdjunctionType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)), freeFunctorValue S E ⊣ forgetValue S E

def adjunctionValue : AdjunctionType.{u} := fun S E =>
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquivValue S E
      homEquiv_naturality_left_symm := fun _ _ => hom_ext S E _ (fun _ => rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

def OperationOnClasses : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u)
    (σ : S.Symbol) (a : Fin (S.arity σ) → Term S X),
    let mk := Quotient.mk (congruenceValue S E X).toSetoid
    (freeObjectValue S E X).val.algebra.op σ (fun i => mk (a i)) = mk (Term.app σ a)

def LiftOnClasses : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u) (A : objectValue.{u, u} S E)
    (a : X → A.val.Carrier) (t : Term S X),
    Hom.toFun (liftValue S E X A a) (Quotient.mk (congruenceValue S E X).toSetoid t) =
      evalValue A.val.algebra a t

def HomExt : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u) (A : objectValue.{u, u} S E)
    (f g : freeObjectValue S E X ⟶ A),
    (∀ x, Hom.toFun f (generatorValue S E X x) = Hom.toFun g (generatorValue S E X x)) → f = g

def ExistsUniqueLift : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u) (A : objectValue.{u, u} S E)
    (a : X → A.val.Carrier),
    ∃! f : freeObjectValue S E X ⟶ A, ∀ x, Hom.toFun f (generatorValue S E X x) = a x

def MapOnClasses : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X Y : Type u)
    (f : X ⟶ Y) (t : Term S X),
    Hom.toFun ((freeFunctorValue S E).map f) (Quotient.mk (congruenceValue S E X).toSetoid t) =
      Quotient.mk (congruenceValue S E Y).toSetoid (SubstitutionSpec.renameValue f.hom.toFun t)

def AdjunctionHomEquiv : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u) (A : objectValue.{u, u} S E),
    (adjunctionValue S E).homEquiv X A = homEquivValue S E X A

def UnitOnElements : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u) (x : X),
    ((adjunctionValue S E).unit.app X).hom.toFun x = generatorValue S E X x

def CounitOnClasses : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (A : objectValue.{u, u} S E)
    (t : Term S A.val.Carrier),
    Hom.toFun ((adjunctionValue S E).counit.app A)
      (Quotient.mk (congruenceValue S E A.val.Carrier).toSetoid t) =
      evalValue A.val.algebra id t

def EmptyCarrier : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u),
    IsEmpty (freeObjectValue S E X).val.Carrier ↔
      IsEmpty X ∧ ∀ σ : S.Symbol, 0 < S.arity σ

end UniversalAlgebra.FreeEquationalSetAlgebraSpec
