import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveBaseChange
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Pi.Basic

/-! Coordinate factors of modules over a finite product of unital rings. -/

noncomputable section

universe i u v

namespace KTheoryFoundations.Specs.FiniteProducts

open CategoryTheory MulOpposite
open scoped BigOperators DirectSum

variable {J : Type i} (R : J → Type u) [∀ j, Ring (R j)]

/-- The tuple supported at one coordinate, viewed in the opposite ring. -/
def supportedScalar (j : J) (a : (R j)ᵐᵒᵖ) : (∀ k, R k)ᵐᵒᵖ :=
  letI := Classical.decEq J
  op (Pi.single j (unop a))

abbrev projection (j : J) : (∀ k, R k) →+* R j := Pi.evalRingHom R j

abbrev idempotent (j : J) := supportedScalar R j 1

@[simp]
theorem projection_supportedScalar (j : J) (a : (R j)ᵐᵒᵖ) :
    (projection R j).op (supportedScalar R j a) = a := by
  classical
  exact unop_injective (Pi.single_eq_same j (unop a))

theorem supportedScalar_mul (j : J) (a : (R j)ᵐᵒᵖ) (r : (∀ k, R k)ᵐᵒᵖ) :
    supportedScalar R j a * r = supportedScalar R j (a * (projection R j).op r) := by
  classical
  apply unop_injective
  change unop r * Pi.single j (unop a) = Pi.single j (unop r j * unop a)
  ext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Pi.single_eq_of_ne h]

theorem mul_supportedScalar (j : J) (a : (R j)ᵐᵒᵖ) (r : (∀ k, R k)ᵐᵒᵖ) :
    r * supportedScalar R j a = supportedScalar R j ((projection R j).op r * a) := by
  classical
  apply unop_injective
  change Pi.single j (unop a) * unop r = Pi.single j (unop a * unop r j)
  ext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Pi.single_eq_of_ne h]

theorem idempotent_commutes (j : J) (r : (∀ k, R k)ᵐᵒᵖ) :
    idempotent R j * r = r * idempotent R j := by
  rw [supportedScalar_mul, mul_supportedScalar, one_mul, mul_one]

@[simp]
theorem idempotent_mul_self (j : J) : idempotent R j * idempotent R j = idempotent R j := by
  rw [supportedScalar_mul, projection_supportedScalar, mul_one]

/-- The fixed points of multiplication by the coordinate idempotent. -/
def coordinateSubmodule (P : RightModuleCat.{max i u,v} (∀ j, R j)) (j : J) :
    Submodule (∀ k, R k)ᵐᵒᵖ P where
  carrier := {x | idempotent R j • x = x}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change idempotent R j • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' r x hx := by
    change idempotent R j • (r • x) = r • x
    rw [← mul_smul, idempotent_commutes, mul_smul, hx]

@[simp]
theorem coordinate_fixed {P : RightModuleCat.{max i u,v} (∀ j, R j)} {j : J}
    (x : coordinateSubmodule R P j) : idempotent R j • (x : P) = x := x.property

theorem mem_coordinateSubmodule_iff {P : RightModuleCat.{max i u,v} (∀ j, R j)} {j : J}
    {x : P} : x ∈ coordinateSubmodule R P j ↔ ∃ y : P, idempotent R j • y = x := by
  constructor
  · intro hx
    exact ⟨x, hx⟩
  · rintro ⟨y, rfl⟩
    change idempotent R j • (idempotent R j • y) = idempotent R j • y
    rw [← mul_smul, idempotent_mul_self]

private instance coordinateSMul (P : RightModuleCat.{max i u,v} (∀ j, R j)) (j : J) :
    SMul (R j)ᵐᵒᵖ (coordinateSubmodule R P j) :=
  ⟨fun a x => supportedScalar R j a • x⟩

private theorem coordinate_action_factors (P : RightModuleCat.{max i u,v} (∀ j, R j)) (j : J)
    (r : (∀ k, R k)ᵐᵒᵖ) (x : coordinateSubmodule R P j) :
    (projection R j).op r • x = r • x := by
  apply Subtype.ext
  change supportedScalar R j ((projection R j).op r) • (x : P) = r • (x : P)
  rw [← mul_one ((projection R j).op r), ← mul_supportedScalar, mul_smul, coordinate_fixed]

/-- The coordinate summand, with the action of the coordinate ring. -/
def coordinate (P : RightModuleCat.{max i u,v} (∀ j, R j)) (j : J) :
    RightModuleCat.{u,v} (R j) :=
  letI : Module (R j)ᵐᵒᵖ (coordinateSubmodule R P j) :=
    Function.Surjective.moduleLeft (projection R j).op
      (fun a => ⟨supportedScalar R j a, projection_supportedScalar R j a⟩)
      (coordinate_action_factors R P j)
  ModuleCat.of (R j)ᵐᵒᵖ (coordinateSubmodule R P j)

theorem coordinate_restrict_smul {P : RightModuleCat.{max i u,v} (∀ j, R j)} {j : J}
    (r : (∀ k, R k)ᵐᵒᵖ) (x : coordinate R P j) :
    (projection R j).op r • x =
      @SMul.smul (∀ k, R k)ᵐᵒᵖ (coordinateSubmodule R P j) inferInstance r x :=
  coordinate_action_factors R P j r x

def coordinateMap {P Q : RightModuleCat.{max i u,v} (∀ j, R j)} (f : P ⟶ Q) (j : J) :
    coordinate R P j ⟶ coordinate R Q j :=
  ConcreteCategory.ofHom (X := coordinate R P j) (Y := coordinate R Q j)
    { toFun := fun x => ⟨f x.val, by
        change idempotent R j • f x.val = f x.val
        rw [← f.hom.map_smul, coordinate_fixed R x]⟩
      map_add' := fun x y => Subtype.ext (f.hom.map_add x.val y.val)
      map_smul' := fun a x => Subtype.ext (f.hom.map_smul (supportedScalar R j a) x.val) }

def coordinateFunctor (j : J) :
    RightModuleCat.{max i u,v} (∀ j, R j) ⥤ RightModuleCat.{u,v} (R j) where
  obj P := coordinate R P j
  map f := coordinateMap R f j
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Assemble the family using the action through each coordinate projection. -/
def assemble (P : ∀ j, RightModuleCat.{u,v} (R j)) :
    RightModuleCat.{max i u,max i v} (∀ j, R j) :=
  letI : Module (∀ j, R j)ᵐᵒᵖ (∀ j, P j) :=
    Module.compHom _ (RingHom.pi fun j => (projection R j).op)
  ModuleCat.of (∀ j, R j)ᵐᵒᵖ (∀ j, P j)

def assembleMap {P Q : ∀ j, RightModuleCat.{u,v} (R j)} (f : ∀ j, P j ⟶ Q j) :
    assemble R P ⟶ assemble R Q :=
  ConcreteCategory.ofHom (X := assemble R P) (Y := assemble R Q)
    { toFun := fun x j => f j (x j)
      map_add' := fun x y => funext fun j => (f j).hom.map_add (x j) (y j)
      map_smul' := fun r x => funext fun j => (f j).hom.map_smul ((projection R j).op r) (x j) }

def assembleFunctor :
    (∀ j, RightModuleCat.{u,v} (R j)) ⥤ RightModuleCat.{max i u,max i v} (∀ j, R j) where
  obj := assemble R
  map := assembleMap R
  map_id _ := rfl
  map_comp _ _ := rfl

def TensorCoordinate : Prop :=
  ∀ {J : Type i} (R : J → Type u) [∀ j, Ring (R j)]
    (P : RightModuleCat.{max i u,v} (∀ j, R j)) (j : J),
    ∃ e : BaseChange.obj (projection R j) P ≃ₗ[(R j)ᵐᵒᵖ] coordinate R P j,
      ∀ (x : P) (a : R j), (e (BaseChange.tmul (projection R j) x a)).val =
        supportedScalar R j (op a) • x

def CoordinateDecomposition : Prop :=
  ∀ {J : Type i} (R : J → Type u) [∀ j, Ring (R j)] [Fintype J]
    (P : RightModuleCat.{max i u,v} (∀ j, R j)),
    ∃ e : P ≃ₗ[(∀ j, R j)ᵐᵒᵖ] (⨁ j, coordinateSubmodule R P j),
      (∀ (x : P) (j : J), (e x j).val = idempotent R j • x) ∧
      (∀ x, e.symm x = ∑ j, (x j).val)

def FiniteProjectiveAssembly : Prop :=
  ∀ {J : Type i} (R : J → Type u) [∀ j, Ring (R j)] [Fintype J]
    (P : ∀ j, FiniteProjective.{u,v} (R j)),
    IsFiniteProjective (∀ j, R j) (assemble R (fun j => (P j).obj))

def ProjectiveEquivalence : Prop :=
  ∀ {J : Type i} (R : J → Type u) [∀ j, Ring (R j)] [Fintype J],
  ∃ E : FiniteProjective.{max i u,max i v} (∀ j, R j) ≌ (∀ j, FiniteProjective.{u,max i v} (R j)),
    (∀ j, E.functor ⋙ Pi.eval _ j ⋙ inclusion (R j) =
      inclusion (∀ j, R j) ⋙ coordinateFunctor R j) ∧
    E.inverse ⋙ inclusion (∀ j, R j) =
      Functor.pi (fun j => inclusion (R j)) ⋙ assembleFunctor R

def KZeroDirectSum : Prop :=
  ∀ {J : Type i} (R : J → Type u) [∀ j, Ring (R j)] [Fintype J],
  ∃ e : KZero (∀ j, R j) ≃+ (⨁ j, KZero (R j)),
    ∀ j, BaseChange.KZeroMapFormula (projection R j)
      ((DFinsupp.evalAddMonoidHom j).comp e.toAddMonoidHom)

end KTheoryFoundations.Specs.FiniteProducts
