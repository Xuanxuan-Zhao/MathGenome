import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CubeTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CoverFilter

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Topology
open JointFoundations.FND07.Cube JointFoundations.FND07.Core
namespace Specs.JointFoundations.FND07

def binaryCubeCompact_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    booleanPrimeIdealPrinciple E → ∀ S Y low high, binaryCarrier E Y low high →
      ∃ X T B, cubeData E S Y X T B ∧ isCompact E X T

end Specs.JointFoundations.FND07
