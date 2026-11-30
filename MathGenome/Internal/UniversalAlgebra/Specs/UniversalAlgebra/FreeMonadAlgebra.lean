import Mathlib.CategoryTheory.Monad.Algebra

namespace Specs.UniversalAlgebra.FreeMonadAlgebra

open CategoryTheory

universe v u

-- The base category is locally small in its arbitrary hom universe `v`.

def freeObjType :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C), C → Monad.Algebra T

/-- The free algebra on `P` has carrier `TP` and structure map `μ_P`. -/
def freeObjValue {C : Type u} [Category.{v} C] (T : Monad C) (P : C) :
    Monad.Algebra T where
  A := T.obj P
  a := T.μ.app P
  unit := T.left_unit P
  assoc := (T.assoc P).symm

def homEquivType :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C) (P : C) (A : Monad.Algebra T),
    (freeObjValue T P ⟶ A) ≃ (P ⟶ A.A)

/-- The hom-set equivalence of the free–forgetful adjunction. -/
def homEquivValue {C : Type u} [Category.{v} C]
    (T : Monad C) (P : C) (A : Monad.Algebra T) :
    (freeObjValue T P ⟶ A) ≃ (P ⟶ A.A) :=
  T.adj.homEquiv P A

def homEquivApply : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C) {P : C} {A : Monad.Algebra T}
    (h : freeObjValue T P ⟶ A),
    homEquivValue T P A h = T.η.app P ≫ h.f

def homEquivSymmApply : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C) {P : C} {A : Monad.Algebra T}
    (g : P ⟶ A.A),
    ((homEquivValue T P A).symm g).f = T.map g ≫ A.a

def homEquivNaturalityLeft : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C) {P P' : C} {A : Monad.Algebra T}
    (k : P' ⟶ P) (h : freeObjValue T P ⟶ A),
    homEquivValue T P' A (T.free.map k ≫ h) = k ≫ homEquivValue T P A h

def homEquivNaturalityRight : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C) {P : C} {A B : Monad.Algebra T}
    (h : freeObjValue T P ⟶ A) (m : A ⟶ B),
    homEquivValue T P B (h ≫ m) = homEquivValue T P A h ≫ m.f

def homEquivNaturalityLeftSymm : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C) {P P' : C} {A : Monad.Algebra T}
    (k : P' ⟶ P) (g : P ⟶ A.A),
    (homEquivValue T P' A).symm (k ≫ g) = T.free.map k ≫ (homEquivValue T P A).symm g

def homEquivNaturalityRightSymm : Prop :=
  ∀ {C : Type u} [Category.{v} C] (T : Monad C) {P : C} {A B : Monad.Algebra T}
    (g : P ⟶ A.A) (m : A ⟶ B),
    (homEquivValue T P B).symm (g ≫ m.f) = (homEquivValue T P A).symm g ≫ m

end Specs.UniversalAlgebra.FreeMonadAlgebra
