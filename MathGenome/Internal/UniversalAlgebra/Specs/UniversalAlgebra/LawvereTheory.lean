import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.Sigma

/-! The arity-indexed data and independent specifications for F01. -/

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra

/-- The skeleton of finite sets, with the object of arity `n` represented by `Fin n`. -/
structure FinSetSkeleton where
  arity : Nat

instance FinSetSkeleton.category : SmallCategory FinSetSkeleton where
  Hom X Y := Fin X.arity → Fin Y.arity
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace FinSetSkeleton

open Opposite

/-- The opposite arrow corresponding to an ordinary finite set map. -/
def reverseMap {n m : Nat} (f : Fin m → Fin n) : op (mk n) ⟶ op (mk m) :=
  Quiver.Hom.op (show mk m ⟶ mk n from f)

@[simp] theorem reverseMap_id (n : Nat) :
    reverseMap (id : Fin n → Fin n) = 𝟙 (op (mk n)) := rfl

@[simp] theorem reverseMap_comp {n m k : Nat} (f : Fin m → Fin n) (g : Fin k → Fin m) :
    reverseMap f ≫ reverseMap g = reverseMap (f ∘ g) := rfl

/-- A chosen enumeration of the disjoint union gives the product in the opposite skeleton. -/
def sumFan {I : Type w} (a : I → FinSetSkeletonᵒᵖ) {p : Nat}
    (e : (Σ i, Fin (a i).unop.arity) ≃ Fin p) : Fan a :=
  Fan.mk (op (mk p)) fun i => Quiver.Hom.op
    (show (a i).unop ⟶ mk p from fun j => e ⟨i, j⟩)

/-- The specified power of the singleton in the opposite skeleton. -/
def powerFan (n : Nat) : Fan (fun _ : Fin n => op (mk 1)) :=
  Fan.mk (op (mk n)) fun i => reverseMap (fun _ : Fin 1 => i)

end FinSetSkeleton

/-- A category with the natural numbers as its indexed objects. -/
structure ArityCategory where
  Hom : Nat → Nat → Type u
  id : ∀ n, Hom n n
  comp : ∀ {n m k}, Hom n m → Hom m k → Hom n k
  id_comp : ∀ {n m} (f : Hom n m), comp (id n) f = f
  comp_id : ∀ {n m} (f : Hom n m), comp f (id m) = f
  assoc : ∀ {n m k l} (f : Hom n m) (g : Hom m k) (h : Hom k l),
    comp (comp f g) h = comp f (comp g h)

namespace ArityCategory

/-- Using a category-indexed copy of the arities keeps its instance local to that category. -/
structure Obj (_ : ArityCategory.{u}) where
  arity : Nat

instance category (C : ArityCategory.{u}) : Category.{u} C.Obj where
  Hom X Y := C.Hom X.arity Y.arity
  id X := C.id X.arity
  comp f g := C.comp f g
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

end ArityCategory

/-- Arity-indexed category data with the arrows of the identity-on-objects functor. -/
structure LawvereTheoryData extends ArityCategory.{u} where
  pure : ∀ {n m}, (Fin m → Fin n) → Hom n m
  pure_id : ∀ n, pure (_root_.id : Fin n → Fin n) = id n
  pure_comp : ∀ {n m k} (f : Fin m → Fin n) (g : Fin k → Fin m),
    pure (f ∘ g) = comp (pure f) (pure g)

namespace LawvereTheoryData

open Opposite

abbrev Obj (D : LawvereTheoryData.{u}) := D.toArityCategory.Obj

abbrev obj (D : LawvereTheoryData.{u}) (n : Nat) : D.Obj := ⟨n⟩

/-- The chosen projection from arity `n` to arity `1`. -/
def π (D : LawvereTheoryData.{u}) {n : Nat} (i : Fin n) : D.Hom n 1 :=
  D.pure (fun _ => i)

def components (D : LawvereTheoryData.{u}) (n m : Nat) :
    D.Hom n m → (Fin m → D.Hom n 1) :=
  fun f i => D.comp f (D.π i)

/-- The identity-on-arities functor specified by the pure arrows. -/
def J (D : LawvereTheoryData.{u}) : FinSetSkeletonᵒᵖ ⥤ D.Obj where
  obj X := D.obj X.unop.arity
  map f := D.pure f.unop
  map_id X := D.pure_id X.unop.arity
  map_comp f g := D.pure_comp f.unop g.unop

/-- The power fan formed by the chosen projections. -/
def powerFan (D : LawvereTheoryData.{u}) (n : Nat) : Fan (fun _ : Fin n => D.obj 1) :=
  Fan.mk (D.obj n) fun i => D.π i

/-- A fan obtained by applying the pure arrows of the chosen finite product. -/
def sumFan (D : LawvereTheoryData.{u}) {I : Type w} (a : I → D.Obj) {p : Nat}
    (e : (Σ i, Fin (a i).arity) ≃ Fin p) : Fan a :=
  Fan.mk (D.obj p) fun i => D.pure (fun j => e ⟨i, j⟩)

end LawvereTheoryData

/-- An arity-indexed category and pure arrows in which the specified powers of one exist. -/
structure LawvereTheory extends LawvereTheoryData.{u} where
  power_bijective : ∀ n m, Function.Bijective (toLawvereTheoryData.components n m)

namespace LawvereTheory

open Opposite

abbrev Obj (L : LawvereTheory.{u}) := L.toLawvereTheoryData.Obj

abbrev obj (L : LawvereTheory.{u}) (n : Nat) : L.Obj := ⟨n⟩

abbrev π (L : LawvereTheory.{u}) {n : Nat} (i : Fin n) : L.Hom n 1 :=
  L.toLawvereTheoryData.π i

abbrev J (L : LawvereTheory.{u}) := L.toLawvereTheoryData.J

abbrev powerFan (L : LawvereTheory.{u}) := L.toLawvereTheoryData.powerFan

/-- A theory morphism fixes all arities, is functorial on arrows, and preserves pure arrows. -/
@[ext] structure Morphism (L K : LawvereTheory.{u}) where
  map : ∀ {n m}, L.Hom n m → K.Hom n m
  map_id : ∀ n, map (L.id n) = K.id n
  map_comp : ∀ {n m k} (f : L.Hom n m) (g : L.Hom m k),
    map (L.comp f g) = K.comp (map f) (map g)
  map_pure : ∀ {n m} (f : Fin m → Fin n), map (L.pure f) = K.pure f

/-- The preservation condition cutting out the full subcategory of set-valued models. -/
def modelProperty (L : LawvereTheory.{u}) : ObjectProperty (L.Obj ⥤ Type v) :=
  fun M => PreservesFiniteProducts M

end LawvereTheory
end UniversalAlgebra

namespace Specs.UniversalAlgebra.LawvereTheory

open _root_.UniversalAlgebra Opposite

def OperationType : Type (u + 1) := LawvereTheory.{u} → Nat → Type u

def operation : OperationType.{u} := fun L n => L.Hom n 1

set_option linter.checkUnivs false in
def ModelType := LawvereTheory.{u} → Type (max u (v + 1))

abbrev model : ModelType.{u, v} := fun L => (L.modelProperty.{u, v}).FullSubcategory

set_option linter.checkUnivs false in
def UnderlyingType : Type (max (u + 1) (v + 1)) :=
  (L : LawvereTheory.{u}) → model.{u, v} L ⥤ Type v

def underlying : UnderlyingType.{u, v} :=
  fun L => (L.modelProperty.{u, v}).ι ⋙ (evaluation L.Obj (Type v)).obj (L.obj 1)

def firstPowerEquiv : (X : Type v) → (Fin 1 → X) ≃ X :=
  fun X => Equiv.funUnique (Fin 1) X

def SetPowerType : Type (v + 1) := Type v → Nat → Type v

def setPower : SetPowerType.{v} := fun X n => Fin n → X

def ZerothPowerEquivType : Type (v + 1) := (X : Type v) → (Fin 0 → X) ≃ (PUnit : Type v)

def zerothPowerEquiv : ZerothPowerEquivType.{v} := fun X =>
  { toFun := fun _ => PUnit.unit
    invFun := fun _ => Fin.elim0
    left_inv := fun _ => funext fun i => i.elim0
    right_inv := fun x => by cases x; rfl }

def FirstPowerEquivType : Type (v + 1) := (X : Type v) → (Fin 1 → X) ≃ X

def TupleEquivType : Type (u + 1) :=
  (L : LawvereTheory.{u}) → (n m : Nat) → L.Hom n m ≃ (Fin m → L.Hom n 1)

noncomputable def tupleEquiv : TupleEquivType.{u} :=
  fun L n m => Equiv.ofBijective (L.toLawvereTheoryData.components n m) (L.power_bijective n m)

def SkeletonSumIsLimit : Prop :=
  ∀ {I : Type w} (a : I → FinSetSkeletonᵒᵖ) {p : Nat}
    (e : (Σ i, Fin (a i).unop.arity) ≃ Fin p),
    Nonempty (IsLimit (FinSetSkeleton.sumFan a e))

def TheorySumIsLimit : Prop :=
  ∀ (L : LawvereTheory.{u}) {I : Type w} (a : I → L.Obj) {p : Nat}
    (e : (Σ i, Fin (a i).arity) ≃ Fin p),
    Nonempty (IsLimit (L.toLawvereTheoryData.sumFan a e))

def PowerCriterion : Prop :=
  ∀ D : LawvereTheoryData.{u},
    PreservesFiniteProducts D.J ↔ ∀ n m, Function.Bijective (D.components n m)

def RealizesFunctor : Prop :=
  ∀ (C : ArityCategory.{u}) (F : FinSetSkeletonᵒᵖ ⥤ C.Obj),
    (∀ X, F.obj X = (⟨X.unop.arity⟩ : C.Obj)) → PreservesFiniteProducts F →
      ∃ L : LawvereTheory.{u}, L.toArityCategory = C ∧ HEq L.J F

def JPreserves : Prop := ∀ L : LawvereTheory.{u}, PreservesFiniteProducts L.J

def SkeletonHasProducts : Prop := HasFiniteProducts FinSetSkeletonᵒᵖ

def HasProducts : Prop := ∀ L : LawvereTheory.{u}, HasFiniteProducts L.Obj

def ZeroIsTerminal : Prop := ∀ L : LawvereTheory.{u}, Nonempty (IsTerminal (L.obj 0))

def FunctorType : Type (u + 1) :=
  ∀ {L K : LawvereTheory.{u}}, L.Morphism K → (L.Obj ⥤ K.Obj)

def toFunctor : FunctorType.{u} := fun {_L K} F =>
  { obj := fun X => K.obj X.arity
    map := fun f => F.map f
    map_id := fun X => F.map_id X.arity
    map_comp := F.map_comp }

def CommutesWithJ : Prop :=
  ∀ {L K : LawvereTheory.{u}} (F : L.Morphism K), L.J ⋙ toFunctor F = K.J

def StrictFunctorCriterion : Prop :=
  ∀ {L K : LawvereTheory.{u}} (F : L.Obj ⥤ K.Obj), L.J ⋙ F = K.J ↔
    ∃! Q : L.Morphism K, toFunctor Q = F

def CategoryType : Type (u + 1) := Category.{u} LawvereTheory.{u}

def category : CategoryType.{u} where
  Hom L K := L.Morphism K
  id _ :=
    { map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_pure := fun _ => rfl }
  comp F G :=
    { map := fun f => G.map (F.map f)
      map_id := fun n => (congrArg G.map (F.map_id n)).trans (G.map_id n)
      map_comp := fun f g => (congrArg G.map (F.map_comp f g)).trans (G.map_comp _ _)
      map_pure := fun f => (congrArg G.map (F.map_pure f)).trans (G.map_pure f) }
  id_comp _ := LawvereTheory.Morphism.ext rfl
  comp_id _ := LawvereTheory.Morphism.ext rfl
  assoc _ _ _ := LawvereTheory.Morphism.ext rfl

def SetPowerLimit : Prop :=
  ∀ (X : Type v) (n : Nat),
    Nonempty (IsLimit (Fan.mk (f := fun _ : Fin n => X) (Fin n → X)
      (fun i => ↾fun x => x i)))

end Specs.UniversalAlgebra.LawvereTheory
