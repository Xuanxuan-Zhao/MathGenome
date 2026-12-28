import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.AbelianTest
import Mathlib.Algebra.Category.ModuleCat.Kernels

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe v u v' u'

def leftModulesAbelianType : Prop :=
  ∀ (R : Type u) [Ring R], Nonempty (Abelian (ModuleCat.{v} R))

def submoduleQuotientPairType : Prop :=
  ∀ {R : Type u} [Ring R] {M : ModuleCat.{v} R} (S : Submodule R M),
    ShortExactPair (ModuleCat.ofHom S.subtype) (ModuleCat.ofHom S.mkQ)

def moduleFactorizationType : Prop :=
  ∀ {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (f : M ⟶ N),
    Nonempty (IsLimit (ModuleCat.kernelCone f)) ∧
    Nonempty (IsColimit (ModuleCat.cokernelCocone f)) ∧
    ∃ e : ModuleCat.of R (M ⧸ f.hom.ker) ≅ ModuleCat.of R f.hom.range,
      ModuleCat.ofHom f.hom.ker.mkQ ≫ e.hom ≫ ModuleCat.ofHom f.hom.range.subtype = f ∧
      ∀ x : M, (e.hom (f.hom.ker.mkQ x) : f.hom.range).val = f x

def exactIffPreservesPairsType : Prop :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive],
    IsExactFunctor F ↔ ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z),
      ShortExactPair i p → ShortExactPair (F.map i) (F.map p)

end Specs.JointFoundations.FND08
