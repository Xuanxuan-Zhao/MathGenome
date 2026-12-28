import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_03

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Constructible
open JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

/-- Scott's theorem, with a uniform verified syntax program for the levels of L. -/
def scott_type : Prop :=
  ∃ P : Programs, ∀ {V : Type w} [Nonempty V] (E : V → V → Prop),
    (∀ σ ∈ ZFC, satisfies E σ default) →
    (∃ o, Omega.leastInductive E o ∧ ∃ D : Machine E o,
      D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    ((∃ κ, measurableCardinal E κ) → ¬ satisfies E (vEqualsL P) default)

end Specs.JointFoundations.FND02
