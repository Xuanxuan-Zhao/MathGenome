import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Stationarity

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def measurableReflection_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop),
    (∀ σ ∈ ZFC, satisfies E σ default) → ∀ k s, measurableCardinal E k →
    satisfies E (stationary (0 : Fin 2) 1) ![k,s] →
    satisfies E (reflects (0 : Fin 2) 1) ![k,s]

end Specs.JointFoundations.FND02
