import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CccSuccessor

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.Successor

namespace Specs.JointFoundations.FND02.FiniteSupport

/-- The forcing hypothesis uses a check name for the ground omega at
each proper stage. The conclusion ranges over the entire diagram,
whose domain is the successor of the length. -/
def preservation_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
    ∀ C N, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) → laws E N →
    ∀ a Q S T F w, isOrdSet E a → Core.Iterations.inputs E a Q S T →
    System E C false a Q S T F → factors E C F Q S T → Omega.leastInductive E w →
    (∀ i P R B q s, E i a → stage E F i P R B → graphValue E Q i q → graphValue E S i s →
      ∃ o cw, greatest E P R o ∧ check E N o w cw ∧ forcedCcc E C P R q s cw) →
    ∀ i P R B, stage E F i P R B → ccc E P R

def local_type := Reduction.local_type.{u}

end Specs.JointFoundations.FND02.FiniteSupport
