import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Presentability

open CategoryTheory Limits
namespace Specs.JointFoundations.FND08
universe w u

/-- Test on all existing small κ-filtered colimit cocones. -/
def cardinalPresentable_iff_stagesType : Prop :=
  ∀ {C : Type u} [Category.{w} C] (a : C) (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalPresentable a κ ↔
    ∀ {I : Type w} [SmallCategory I] [IsCardinalFiltered I κ]
      (F : I ⥤ C) (c : Cocone F), IsColimit c →
      (∀ f : a ⟶ c.pt, ∃ (i : I) (g : a ⟶ F.obj i), g ≫ c.ι.app i = f) ∧
      (∀ (i j : I) (g : a ⟶ F.obj i) (h : a ⟶ F.obj j),
        g ≫ c.ι.app i = h ≫ c.ι.app j →
        ∃ (k : I) (p : i ⟶ k) (q : j ⟶ k), g ≫ F.map p = h ≫ F.map q)

def cardinalPresentable_retractType : Prop :=
  ∀ {C : Type u} [Category.{w} C] {a b : C} (κ : Cardinal.{w}) [Fact κ.IsRegular],
    Retract a b → CardinalPresentable b κ → CardinalPresentable a κ

def cardinalPresentable_colimitType : Prop :=
  ∀ {C : Type u} [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {K : Type w} [SmallCategory K] (F : K ⥤ C) (c : Cocone F),
    CardinalSmall K κ → IsColimit c → (∀ k, CardinalPresentable (F.obj k) κ) →
    CardinalPresentable c.pt κ

def cardinalAccessible_iff_small_generatorType : Prop :=
  ∀ (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalAccessibleCategory C κ ↔ HasCardinalFilteredColimits C κ ∧
      ∃ P : ObjectProperty C, ObjectProperty.Small.{w} P ∧ P.IsCardinalFilteredGenerator κ

def cardinalLocallyPresentable_iff_accessibleType : Prop :=
  ∀ (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalLocallyPresentable C κ ↔ CardinalAccessibleCategory C κ ∧ HasColimitsOfSize.{w,w} C

def essentiallySmall_cardinalPresentablesType : Prop :=
  ∀ (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalAccessibleCategory C κ →
    EssentiallySmall.{w} (isCardinalPresentable C κ).FullSubcategory

end Specs.JointFoundations.FND08
