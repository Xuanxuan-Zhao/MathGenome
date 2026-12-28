import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CompactFIP
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_02

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega JointFoundations.FND07.Topology
namespace Specs.JointFoundations.FND07

def coverFilter_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    booleanPrimeIdealPrinciple E → ∀ X T C, isTopology E X T →
    incl E C T → covers E X C →
    (¬ ∃ S, incl E S C ∧ isFinite E S ∧ covers E X S) →
    ∃ D F U,
      (∀ B, E B D ↔ ∃ A, E A C ∧ complement E X A B) ∧
      (∀ B, E B D → isClosed E X T B) ∧ finiteIntersectionProperty E X D ∧
      (∀ A, E A F ↔ incl E A X ∧ ∃ V, basicIntersection E X D V ∧ incl E V A) ∧
      properPowerFilter E X F ∧ incl E D F ∧
      powerUltrafilter E X U ∧ incl E F U ∧ incl E D U

end Specs.JointFoundations.FND07
