import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Additive

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe v u

/-- The two outer arrows determine the comparison uniquely, even before abelianity. -/
theorem coimageFactorization {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [HasKernels C] [HasCokernels C] {X Y : C} (f : X ⟶ Y) :
    Abelian.coimage.π f ≫ Abelian.coimageImageComparison f ≫ Abelian.image.ι f = f ∧
    ∀ g : Abelian.coimage f ⟶ Abelian.image f,
      Abelian.coimage.π f ≫ g ≫ Abelian.image.ι f = f →
      g = Abelian.coimageImageComparison f := by
  refine ⟨Abelian.coimage_image_factorisation f, ?_⟩
  intro g hg
  apply (cancel_mono (Abelian.image.ι f)).mp
  apply (cancel_epi (Abelian.coimage.π f)).mp
  exact hg.trans (Abelian.coimage_image_factorisation f).symm

/-- Normality of all monos and epis characterizes invertibility of every comparison. -/
theorem abelianTest (C : Type u) [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [HasKernels C] [HasCokernels C] :
    (∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)) ↔
      IsNormalMonoCategory C ∧ IsNormalEpiCategory C := by
  constructor
  · intro h
    let : Abelian C := Abelian.ofCoimageImageComparisonIsIso
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hm, he⟩ X Y f
    let : Abelian C := {}
    exact Iso.isIso_hom (Abelian.coimageIsoImage f)

theorem comparisonIsoHom {C : Type u} [Category.{v} C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) :
    (Abelian.coimageIsoImage f).hom = Abelian.coimageImageComparison f := rfl

end JointFoundations.FND08
