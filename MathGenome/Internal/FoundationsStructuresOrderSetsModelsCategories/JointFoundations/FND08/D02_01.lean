import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Presentability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FilteredElements
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D02_01

open CategoryTheory Limits
namespace JointFoundations.FND08
universe w u

theorem cardinalPresentable_iff_stages :
  ∀ {C : Type u} [Category.{w} C] (a : C) (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalPresentable a κ ↔
    ∀ {I : Type w} [SmallCategory I] [IsCardinalFiltered I κ]
      (F : I ⥤ C) (c : Cocone F), IsColimit c →
      (∀ f : a ⟶ c.pt, ∃ (i : I) (g : a ⟶ F.obj i), g ≫ c.ι.app i = f) ∧
      (∀ (i j : I) (g : a ⟶ F.obj i) (h : a ⟶ F.obj j),
        g ≫ c.ι.app i = h ≫ c.ι.app j →
        ∃ (k : I) (p : i ⟶ k) (q : j ⟶ k), g ≫ F.map p = h ≫ F.map q) := by
  intro C _ a κ _
  constructor
  · intro ha I _ _ F c hc
    have : IsCardinalPresentable a κ := ha
    have := essentiallySmallSelf I
    exact ⟨fun f => IsCardinalPresentable.exists_hom_of_isColimit κ hc f,
      fun _ _ g h e => IsCardinalPresentable.exists_eq_of_isColimit κ hc g h e⟩
  · intro stages
    refine ⟨fun I _ _ => ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
    have := isFiltered_of_isCardinalFiltered I κ
    obtain ⟨surj, inj⟩ := stages F c hc
    refine Types.FilteredColimit.isColimitOf _ _ (fun f => ?_) inj
    obtain ⟨i, g, hg⟩ := surj f
    exact ⟨i, g, hg.symm⟩

theorem cardinalPresentable_retract :
  ∀ {C : Type u} [Category.{w} C] {a b : C} (κ : Cardinal.{w}) [Fact κ.IsRegular],
    Retract a b → CardinalPresentable b κ → CardinalPresentable a κ := by
  intro C _ a b κ _ r hb
  have : IsCardinalPresentable b κ := hb
  exact r.isCardinalPresentable κ

theorem cardinalPresentable_colimit :
  ∀ {C : Type u} [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {K : Type w} [SmallCategory K] (F : K ⥤ C) (c : Cocone F),
    CardinalSmall K κ → IsColimit c → (∀ k, CardinalPresentable (F.obj k) κ) →
    CardinalPresentable c.pt κ := by
  intro C _ κ _ K _ F c hK hc hF
  have : ∀ k, IsCardinalPresentable (F.obj k) κ := hF
  exact isCardinalPresentable_of_isColimit c hc κ hK

theorem cardinalAccessible_iff_small_generator :
  ∀ (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalAccessibleCategory C κ ↔ HasCardinalFilteredColimits C κ ∧
      ∃ P : ObjectProperty C, ObjectProperty.Small.{w} P ∧ P.IsCardinalFilteredGenerator κ := by
  intro C _ κ _
  constructor
  · intro h
    have : IsCardinalAccessibleCategory C κ := h
    obtain ⟨P, hP, gen⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
    exact ⟨inferInstance, P, hP, gen⟩
  · rintro ⟨hc, P, hP, gen⟩
    have := gen.hasCardinalFilteredGenerator
    exact IsCardinalAccessibleCategory.mk

theorem cardinalLocallyPresentable_iff_accessible :
  ∀ (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalLocallyPresentable C κ ↔ CardinalAccessibleCategory C κ ∧ HasColimitsOfSize.{w,w} C := by
  intro C _ κ _
  constructor
  · intro h
    have : IsCardinalLocallyPresentable C κ := h
    exact ⟨inferInstanceAs (IsCardinalAccessibleCategory C κ), inferInstance⟩
  · rintro ⟨h, hc⟩
    have : IsCardinalAccessibleCategory C κ := h
    exact IsCardinalLocallyPresentable.mk

theorem essentiallySmall_cardinalPresentables :
  ∀ (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular],
    CardinalAccessibleCategory C κ →
    EssentiallySmall.{w} (isCardinalPresentable C κ).FullSubcategory := by
  intro C _ κ _ h
  have : IsCardinalAccessibleCategory C κ := h
  infer_instance

end JointFoundations.FND08
