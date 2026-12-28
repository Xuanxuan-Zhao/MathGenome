import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ModulePresentations

open CategoryTheory Cardinal
attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace Specs.JointFoundations.FND08.D02_07
universe u

def setsPresentable : Prop :=
  ∀ (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : Type u),
    CardinalPresentable X κ ↔ Cardinal.mk X < κ

def setsLocally : Prop :=
  ∀ (κ : Cardinal.{u}) [Fact κ.IsRegular], CardinalLocallyPresentable (Type u) κ

def modulesLocally : Prop :=
  ∀ (A : Type u) [Ring A], CardinalLocallyPresentable (ModuleCat.{u} A) aleph0

def modulesPresentable : Prop :=
  ∀ (A : Type u) [Ring A] (M : ModuleCat.{u} A),
    CardinalPresentable M aleph0 ↔
      ∃ P : Module.Presentation.{u,u} A M, Finite P.G ∧ Finite P.R

end Specs.JointFoundations.FND08.D02_07
