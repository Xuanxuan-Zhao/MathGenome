import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_02

universe w
namespace JointFoundations.FND02.Core
open Omega

/-- A one-to-one set graph with domain d and values in a. -/
def injectionInto {M : Type w} (E : M → M → Prop) (f d a : M) : Prop :=
  finiteSeq E a d f ∧ ∀ i j y, graphValue E f i y → graphValue E f j y → i = j

/-- No internal bijection from any member of omega onto a. -/
def infiniteSet {M : Type w} (E : M → M → Prop) (o a : M) : Prop :=
  ¬ ∃ n, E n o ∧ ∃ f, injectionInto E f n a ∧ isRange E f a

end JointFoundations.FND02.Core

open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
namespace Specs.JointFoundations.FND02

def countableChoiceInjection_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E countableChoiceAx default → ∀ o, leastInductive E o →
      ∀ a, infiniteSet E o a → ∃ f, injectionInto E f o a

end Specs.JointFoundations.FND02
