import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalPlays
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.InternalPlays.Meaning
universe u
namespace PC2D1.FND06.C06_03

def AD {M : Type u} (E : M → M → Prop) (w : M) : Prop :=
  ∀ t b, fullTree E w w t → game E w w t b → determined E w w t b

namespace Expected
def defeat : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ w, Omega.leastInductive E w → ∀ R, isMaps E w w R →
  ∀ r, wellOrdersSet E R r →
    ∃ t b, fullTree E w w t ∧ game E w w t b ∧ ¬ determined E w w t b

def incompatible : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ w, Omega.leastInductive E w → AD E w → ¬ Core.satisfies E Core.choiceAx default
end Expected
end PC2D1.FND06.C06_03
