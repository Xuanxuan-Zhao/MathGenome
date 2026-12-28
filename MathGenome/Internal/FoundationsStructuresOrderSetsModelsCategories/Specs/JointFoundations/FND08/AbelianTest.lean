import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Additive

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe v u

def coimageFactorizationType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    [HasKernels C] [HasCokernels C] {X Y : C} (f : X ⟶ Y),
    Abelian.coimage.π f ≫ Abelian.coimageImageComparison f ≫ Abelian.image.ι f = f ∧
    ∀ g : Abelian.coimage f ⟶ Abelian.image f,
      Abelian.coimage.π f ≫ g ≫ Abelian.image.ι f = f →
      g = Abelian.coimageImageComparison f

def abelianTestType : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    [HasKernels C] [HasCokernels C],
    (∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)) ↔
      IsNormalMonoCategory C ∧ IsNormalEpiCategory C

def comparisonIsoHomType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Abelian C] {X Y : C} (f : X ⟶ Y),
    (Abelian.coimageIsoImage f).hom = Abelian.coimageImageComparison f

end Specs.JointFoundations.FND08
