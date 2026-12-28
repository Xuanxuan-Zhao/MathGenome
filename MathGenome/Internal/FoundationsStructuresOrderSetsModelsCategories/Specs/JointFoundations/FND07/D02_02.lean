import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PointTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Sobriety

universe u
namespace Specs.JointFoundations.FND07
open TopologicalSpace Frames PointTopology

def meetingFilterType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {C : Set X}, irreducibleClosed C →
    CompletelyPrimeFilter {U : Opens X | (C ∩ (U : Set X)).Nonempty}

def closedPointEquivType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    ∃ e : {C : Set X // irreducibleClosed C} ≃ Point (Opens X),
      (∀ C U, e C U ↔ (C.val ∩ (U : Set X)).Nonempty) ∧
      (∀ p, (e.symm p).val = (⋃ U : Opens X, ⋃ (_ : ¬ p U), (U : Set X))ᶜ)

end Specs.JointFoundations.FND07
