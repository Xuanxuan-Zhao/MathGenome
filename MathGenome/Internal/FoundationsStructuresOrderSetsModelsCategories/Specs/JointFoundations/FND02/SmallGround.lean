import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Metatheory

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND03.Hilbert
universe w
namespace Specs.JointFoundations.FND02

/-- The list is standard. The ground and its injection into the copy's
omega are sets in the copy, even for externally ill-founded membership. -/
def smallGround_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  (∀ σ ∈ ZFC, satisfies E σ default) →
  ∀ T : List L.Sentence, (∀ σ ∈ T, Proves ZFC σ ∨ truth E σ default) →
  ∃ o U, leastInductive E o ∧ ¬ voidSet E U ∧ Omega.transSet E U ∧ injectsInto E U o ∧
    ∀ σ ∈ T, inside E {x | E x U} σ default

end Specs.JointFoundations.FND02
