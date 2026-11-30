import Mathlib.CategoryTheory.Monad.Algebra

/-! Auxiliary Result S03: the free algebra of a monad. -/

namespace UniversalAlgebra.FreeMonadAlgebra

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] (T : Monad C)

/-- The free `T`-algebra on `P`, with carrier `TP` and action `μ_P`. -/
abbrev freeObj (P : C) : Monad.Algebra T :=
  T.free.obj P

/-- Restriction to generators, with inverse given by algebraic extension. -/
def homEquiv (P : C) (A : Monad.Algebra T) : (freeObj T P ⟶ A) ≃ (P ⟶ A.A) :=
  T.adj.homEquiv P A

variable {P P' : C} {A B : Monad.Algebra T}

@[simp]
theorem homEquiv_apply (h : freeObj T P ⟶ A) :
    homEquiv T P A h = T.η.app P ≫ h.f := by
  change T.adj.unit.app P ≫ T.forget.map h = _
  rw [Monad.adj_unit]
  rfl

@[simp]
theorem homEquiv_symm_apply (g : P ⟶ A.A) :
    ((homEquiv T P A).symm g).f = T.map g ≫ A.a := by
  change (T.free.map g ≫ T.adj.counit.app A).f = _
  rw [Monad.adj_counit]
  rfl

theorem homEquiv_naturality_left (k : P' ⟶ P) (h : freeObj T P ⟶ A) :
    homEquiv T P' A (T.free.map k ≫ h) = k ≫ homEquiv T P A h :=
  T.adj.homEquiv_naturality_left k h

theorem homEquiv_naturality_right (h : freeObj T P ⟶ A) (m : A ⟶ B) :
    homEquiv T P B (h ≫ m) = homEquiv T P A h ≫ m.f :=
  T.adj.homEquiv_naturality_right h m

theorem homEquiv_naturality_left_symm (k : P' ⟶ P) (g : P ⟶ A.A) :
    (homEquiv T P' A).symm (k ≫ g) = T.free.map k ≫ (homEquiv T P A).symm g :=
  T.adj.homEquiv_naturality_left_symm k g

theorem homEquiv_naturality_right_symm (g : P ⟶ A.A) (m : A ⟶ B) :
    (homEquiv T P B).symm (g ≫ m.f) = (homEquiv T P A).symm g ≫ m :=
  T.adj.homEquiv_naturality_right_symm g m

end UniversalAlgebra.FreeMonadAlgebra
