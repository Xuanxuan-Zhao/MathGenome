import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Data.List.OfFn

open CategoryTheory

universe u

namespace UniversalAlgebra.ListMonadSpec

def listMonadType := CategoryTheory.Monad (Type u)

/-- The categorical monad obtained from the lawful List monad on types. -/
abbrev listMonad : CategoryTheory.Monad (Type u) := ofTypeMonad List

def tupleEquivType := ∀ X : Type u, List X ≃ (Σ n, Fin n → X)

def tupleEquivValue : tupleEquivType.{u} := fun _ => List.equivSigmaTuple

def tupleNaturality : Prop :=
  ∀ {X Y : Type u} (f : X → Y) (s : Σ n, Fin n → X),
    ((tupleEquivValue X).symm s).map f =
      (tupleEquivValue Y).symm ⟨s.1, f ∘ s.2⟩

/-- The word operations and both directions of the natural adjunction bijection. -/
def freeWords : Prop :=
  (∀ (X : Type u), FreeMonoid.toList (1 : FreeMonoid X) = []) ∧
  (∀ {X : Type u} (l r : FreeMonoid X),
    FreeMonoid.toList (l * r) = FreeMonoid.toList l ++ FreeMonoid.toList r) ∧
  (∀ {X : Type u} (x : X), FreeMonoid.toList (FreeMonoid.of x) = [x]) ∧
  (∀ {X : Type u} {M : MonCat.{u}} (h : MonCat.free.obj X ⟶ M) (x : X),
    MonCat.adj.homEquiv X M h x = h (FreeMonoid.of x)) ∧
  (∀ {X : Type u} {M : MonCat.{u}} (g : X → M) (w : FreeMonoid X),
    (MonCat.adj.homEquiv X M).symm (↾g) w = ((FreeMonoid.toList w).map g).prod)

def listMonadFormulas : Prop :=
  (∀ {X Y : Type u} (f : X → Y) (l : List X), listMonad.map (↾f) l = l.map f) ∧
  (∀ {X : Type u} (x : X), listMonad.η.app X x = [x]) ∧
  (∀ {X : Type u} (L : List (List X)), listMonad.μ.app X L = L.flatten)

/-- Identification of the adjunction monad by the actual word coordinates. -/
def inducedMonad : Prop :=
  ∃ i : MonCat.adj.toMonad ≅ listMonad.{u},
    ∀ (X : Type u) (w : FreeMonoid X), i.hom.app X w = FreeMonoid.toList w

def emptyWords : Prop :=
  ∀ (X : Type u) [IsEmpty X], ∀ w : FreeMonoid X, w = FreeMonoid.ofList []

/-- The monoid operations on every algebra's carrier and evaluation of all words. -/
def recoverMonoid : Prop :=
  ∀ A : listMonad.{u}.Algebra, ∃ m : Monoid A.A,
    letI := m
    (1 : A.A) = A.a [] ∧
    (∀ x y : A.A, x * y = A.a [x, y]) ∧
    (∀ w : List A.A, A.a w = w.prod)

/-- Every monoid gives an algebra by taking the ordered product of a word. -/
def productAlgebra : Prop :=
  ∀ M : MonCat.{u}, ∃ A : listMonad.{u}.Algebra,
    A.A = (forget MonCat).obj M ∧ HEq A.a (↾(List.prod : List M → M))

/-- Commutation with evaluation is exactly preservation of the two operations. -/
def algebraMorphism : Prop :=
  ∀ (A B : listMonad.{u}.Algebra) (f : A.A → B.A),
    (∀ w : List A.A, f (A.a w) = B.a (w.map f)) ↔
      f (A.a []) = B.a [] ∧ ∀ x y : A.A, f (A.a [x, y]) = B.a [f x, f y]

/-- The equivalence uses word evaluation and the recovered operations over the base category. -/
def algebraEquivalence : Prop :=
  ∃ E : MonCat.{u} ≌ listMonad.{u}.Algebra,
    E.functor ⋙ listMonad.forget = forget MonCat ∧
    E.inverse ⋙ forget MonCat = listMonad.forget ∧
    (∀ M : MonCat.{u}, HEq (E.functor.obj M).a (↾(List.prod : List M → M))) ∧
    ∀ A : listMonad.{u}.Algebra, ∃ m : Monoid A.A,
      E.inverse.obj A = @MonCat.of A.A m ∧
      letI := m
      (1 : A.A) = A.a [] ∧ ∀ x y : A.A, x * y = A.a [x, y]

end UniversalAlgebra.ListMonadSpec
