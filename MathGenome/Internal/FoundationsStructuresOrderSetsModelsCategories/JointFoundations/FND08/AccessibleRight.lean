import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RestrictedYoneda
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D02_04

open CategoryTheory Limits Opposite
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (restrictedYoneda)
universe w u v

/-- Test the image cocone on a small model of the presentables in D. -/
theorem accessibleRight {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D]
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) : Functor.IsAccessible.{w} G := by
  obtain ⟨κ, hκ, hC⟩ := IsLocallyPresentable.exists_cardinal C
  obtain ⟨μ, hμ, hD⟩ := IsLocallyPresentable.exists_cardinal D
  let P := isCardinalPresentable D μ
  let e := equivSmallModel.{w} P.FullSubcategory
  let i := e.inverse ⋙ P.ι
  have hi (X : D) : i.essImage X ↔ IsCardinalPresentable X μ := by
    constructor
    · rintro ⟨a, ⟨s⟩⟩
      have : IsCardinalPresentable (i.obj a) μ := (e.inverse.obj a).property
      exact isCardinalPresentable_of_iso s μ
    · intro h
      let Y : P.FullSubcategory := ⟨X, h⟩
      exact ⟨e.functor.obj Y, ⟨P.ι.mapIso (e.unitIso.symm.app Y)⟩⟩
  obtain ⟨hfull, hfaith, _⟩ := restrictedYonedaRecognition μ i hi
  obtain ⟨θ, ht, _, hp⟩ := uniformlyEventuallyPresentable κ hC (fun a => F.obj (i.obj a))
  have : Fact θ.IsRegular := ⟨ht⟩
  have hreg : Fact (θ ⊔ μ).IsRegular :=
    ⟨iteInduction (fun _ => Fact.out) (fun _ => Fact.out)⟩
  refine ⟨θ ⊔ μ, hreg, ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩⟩
  apply isColimitOfReflects (restrictedYoneda i)
  apply evaluationJointlyReflectsColimits
  intro a
  let X := i.obj a.unop
  have : IsCardinalPresentable (F.obj X) (θ ⊔ μ) := hp _ le_sup_left a.unop
  have : (G ⋙ coyoneda.obj (op X)).IsCardinalAccessible (θ ⊔ μ) :=
    Functor.isCardinalAccessible_of_natIso
      (show coyoneda.obj (op (F.obj X)) ≅ G ⋙ coyoneda.obj (op X) from
        adj.compCoyonedaIso.app (op X)) _
  have := (G ⋙ coyoneda.obj (op X)).preservesColimitsOfShape_of_isCardinalAccessible (θ ⊔ μ) J
  exact isColimitOfPreserves (G ⋙ coyoneda.obj (op X)) hc

end JointFoundations.FND08
