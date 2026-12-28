import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Models
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C05_01

open CategoryTheory HomotopicalAlgebra DerivedFormalization

namespace Specs.JointFoundations.FND08.ReplacementLocalization

universe v u v' u'

def isLocalization : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] (r : Model.Replacement C),
    r.localization.IsLocalization (weakEquivalences C)

def inverts : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] (r : Model.Replacement C),
    (weakEquivalences C).IsInvertedBy r.localization

/-- Package the localization witness used to form the functor into the full subcategory. -/
def precomposition : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] (r : Model.Replacement C)
    (E : Type u') [Category.{v'} E],
    ∃ h : r.localization.IsLocalization (weakEquivalences C),
      letI := h
      let P := Localization.whiskeringLeftFunctor r.localization (weakEquivalences C) E
      P.IsEquivalence ∧ HasQuasiInverse P ∧
        ∀ F G : BifibrantObject.HoCat C ⥤ E,
          Function.Bijective (fun α : F ⟶ G => Functor.whiskerLeft r.localization α)

end Specs.JointFoundations.FND08.ReplacementLocalization
