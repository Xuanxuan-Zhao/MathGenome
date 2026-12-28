import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Hierarchy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_02

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Constructible
open JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

-- b = false gives L and b = true gives L[a]. The two ordinal cases express
-- the bound by max(aleph_0, |i|), with equipotence in the infinite case.
def levelSizes_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ o, Omega.leastInductive E o →
  ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ (b : Bool) (a i : M), isOrdSet E i →
    ∃ m, level E P false b a i m ∧
      (E i o → injectsInto E m o) ∧ (setIncl E o i → sameSize E m i)

end Specs.JointFoundations.FND02
