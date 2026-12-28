import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.RegularOpen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PointTopology

namespace Specs.JointFoundations.FND07
open _root_.JointFoundations.FND07 Frames TopologicalSpace

def realRegularOpenPointless : Prop :=
  (∀ U : Opens ℝ, U ∈ Set.range realOpenNucleus ↔
    (U : Set ℝ) = interior (closure (U : Set ℝ))) ∧
  Nontrivial RealRegularOpen ∧ IsEmpty (Point RealRegularOpen) ∧
  ¬ Spatial RealRegularOpen

end Specs.JointFoundations.FND07
