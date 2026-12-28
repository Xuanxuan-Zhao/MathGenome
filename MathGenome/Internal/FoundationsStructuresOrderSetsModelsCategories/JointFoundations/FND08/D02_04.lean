import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.GraphPresentations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D02_04

open CategoryTheory Limits Specs.JointFoundations.FND08.Graph
namespace JointFoundations.FND08
universe w u

theorem locallyPresentableEnlargement (C : Type u) [Category.{w} C]
    (κ μ : Cardinal.{w}) [Fact κ.IsRegular] [Fact μ.IsRegular]
    (hC : IsCardinalLocallyPresentable C κ) (h : κ ≤ μ) :
    IsCardinalLocallyPresentable C μ := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator C κ
  obtain ⟨hp, Q, _, hQ, hcover⟩ := Graph.graphSmall μ P
    (hP.le_isCardinalPresentable.trans (isCardinalPresentable_monotone C h))
  have gen : (pieces P μ).IsCardinalFilteredGenerator μ := by
    refine ⟨hp, fun X => ?_⟩
    obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
    obtain ⟨hf, F, hF⟩ := Graph.graphPresentation μ p.diag
    obtain ⟨ι, _, ⟨hc⟩⟩ := hF (Cocone.mk X p.ι) p.isColimit
    exact ⟨Part J μ, inferInstance, hf, ⟨{
      toColimitPresentation := ⟨F.diagram, ι, hc⟩
      prop_diag_obj := fun S => ⟨J, inferInstance, p.diag, p.prop_diag_obj, S, rfl⟩
    }⟩⟩
  exact { toHasCardinalFilteredGenerator :=
            (gen.of_le_isoClosure hcover (hQ.trans hp)).hasCardinalFilteredGenerator
          toHasColimitsOfSize := inferInstance }

theorem uniformlyEventuallyPresentable {C : Type u} [Category.{w} C]
    (κ : Cardinal.{w}) [hk : Fact κ.IsRegular] (hC : IsCardinalLocallyPresentable C κ)
    {I : Type w} (X : I → C) :
    ∃ θ : Cardinal.{w}, θ.IsRegular ∧ κ ≤ θ ∧
      ∀ μ : Cardinal.{w}, ∀ [Fact μ.IsRegular], θ ≤ μ → ∀ i, IsCardinalPresentable (X i) μ := by
  let : IsAccessibleCategory.{w} C := ⟨⟨κ, hk, inferInstance⟩⟩
  obtain ⟨ν, hν, hX⟩ := ObjectProperty.le_isCardinalPresentable (ObjectProperty.ofObj X)
  refine ⟨max κ ν, ?_, le_max_left _ _, fun μ _ h i => ?_⟩
  · rcases max_choice κ ν with e | e
    · rw [e]; exact hk.out
    · rw [e]; exact hν.out
  · exact isCardinalPresentable_monotone C ((le_max_right κ ν).trans h) _ (hX _ ⟨i⟩)

theorem eventuallyPresentable {C : Type u} [Category.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hC : IsCardinalLocallyPresentable C κ) (X : C) :
    ∃ θ : Cardinal.{w}, θ.IsRegular ∧ κ ≤ θ ∧
      ∀ μ : Cardinal.{w}, ∀ [Fact μ.IsRegular], θ ≤ μ → IsCardinalPresentable X μ := by
  obtain ⟨θ, ht, hle, h⟩ := uniformlyEventuallyPresentable κ hC (fun _ : PUnit.{w+1} => X)
  exact ⟨θ, ht, hle, fun μ _ hm => h μ hm PUnit.unit⟩

end JointFoundations.FND08
