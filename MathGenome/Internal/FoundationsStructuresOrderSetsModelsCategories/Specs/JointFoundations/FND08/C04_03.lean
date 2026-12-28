import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ExactStructure

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08
universe v u
attribute [local instance] Abelian.hasFiniteBiproducts

def firstShortExactIffMonoType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Abelian C] {X Y : C} (i : X ⟶ Y),
    FirstMap (C := C) (fun ⦃_ _ _⦄ j q => ShortExactPair j q) i ↔ Mono i

def secondShortExactIffEpiType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Abelian C] {Y Z : C} (p : Y ⟶ Z),
    SecondMap (C := C) (fun ⦃_ _ _⦄ j q => ShortExactPair j q) p ↔ Epi p

def abelianExactStructureType : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C],
    IsExactStructure (C := C) (fun ⦃_ _ _⦄ i p => ShortExactPair i p)

end Specs.JointFoundations.FND08
