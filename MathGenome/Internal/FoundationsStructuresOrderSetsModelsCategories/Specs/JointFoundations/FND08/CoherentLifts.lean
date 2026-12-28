import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Coherent

namespace Specs.JointFoundations.FND08
universe u v

def coherentQuasicategoryType : Prop :=
  ∀ (A : Type v) [SimplicialCategory.{u} A], LocallyKan A →
    IsQuasicategory (CoherentNerve A)

def coherentInnerType : Prop :=
  ∀ {A B : Type v} [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
    (F : SimplicialFunctor A B), LocallyKan A → LocallyKan B →
    (∀ a b, IsKanFibration (F.map a b)) → IsInnerFibration (CoherentNerveMap F)

def coherentTrivialType : Prop :=
  ∀ {A B : Type v} [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
    (F : SimplicialFunctor A B), LocallyKan A → LocallyKan B →
    Function.Surjective F.obj → (∀ a b, IsTrivialKanFibration (F.map a b)) →
    IsTrivialKanFibration (CoherentNerveMap F)

end Specs.JointFoundations.FND08
