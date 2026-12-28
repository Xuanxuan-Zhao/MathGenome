import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Category.ModuleCat.Basic

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe v u v' u'

def PreadditiveDataType :=
  ∀ (C : Type u) [Category.{v} C], Type (max u v)

/-- Abelian group structures on hom sets with composition additive in both arguments. -/
abbrev PreadditiveData (C : Type u) [Category.{v} C] :
    Type (max u v) :=
  Preadditive C

def IsAdditiveCategoryType :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C], Prop

/-- The additional condition on a preadditive category includes the empty biproduct (Fin 0). -/
abbrev IsAdditiveCategory (C : Type u) [Category.{v} C] [Preadditive C] :
    Prop :=
  HasFiniteBiproducts C

def IsAdditiveFunctorType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D), Prop

/-- Preservation of addition on hom groups gives the group homomorphisms F.mapAddHom. -/
abbrev IsAdditiveFunctor {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) :
    Prop :=
  F.Additive

def ShortExactPairType :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z), Prop

/-- A kernel–cokernel pair, without requiring kernels or cokernels of unrelated arrows. -/
abbrev ShortExactPair {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) :
    Prop :=
  ∃ h : i ≫ p = 0, Nonempty (IsLimit (KernelFork.ofι i h)) ∧
    Nonempty (IsColimit (CokernelCofork.ofπ p h))

def AbelianDataType :=
  ∀ (C : Type u) [Category.{v} C], Type (max u v)

/-- Preadditivity, finite products, kernels, cokernels and normality of all monos and epis. -/
abbrev AbelianData (C : Type u) [Category.{v} C] :
    Type (max u v) :=
  Abelian C

def IsExactFunctorType :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive], Prop

/-- An additive functor is exact when it preserves every kernel and every cokernel. -/
abbrev IsExactFunctor {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] :
    Prop :=
  (∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesLimit (parallelPair f 0) F) ∧
  (∀ ⦃X Y : C⦄ (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F)

def LeftModulesType :=
  ∀ (R : Type u) [Ring R], Type (max u (v + 1))

/-- Left modules with carriers in universe v over a possibly noncommutative unital ring. -/
abbrev LeftModules (R : Type u) [Ring R] :
    Type (max u (v + 1)) :=
  ModuleCat.{v} R

end Specs.JointFoundations.FND08
