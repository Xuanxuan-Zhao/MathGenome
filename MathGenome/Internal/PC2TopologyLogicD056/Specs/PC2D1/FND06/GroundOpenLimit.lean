import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundCodes
universe u
namespace PC2D1.FND06.GroundOpenLimit.Expected
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Core.Recursion PC2D1.FND06.GroundCodes

def tailBound : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o a f n : M},
    SetTheory.models E Core.ZFC → leastInductive E o → Two E a →
    graphOn E f o → (∀ i, E i o → ∀ U, graphValue E f i U → OpenTable E o a U) →
    E n o → ∃ k, E k o ∧ ∃ T, OpenTable E o a T ∧ MassBound E o a T n ∧
      ∀ x, finiteSeq E a o x →
        (∃ i, E i o ∧ ∃ U, graphValue E f i U ∧ Inside E U x) →
        (¬ ∃ j, E j k ∧ ∃ V, graphValue E f j V ∧ Inside E V x) →
        Inside E T x
end PC2D1.FND06.GroundOpenLimit.Expected
