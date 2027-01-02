import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_09

universe u
namespace PC2D1.FND06.Erasure.Expected
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion
open InternalPlays.Meaning

def erase : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ k, Core.measurableCardinal E k → ∀ w a t b p q D V, game E w a t b →
    alternates E w p → alternates E w q → opposite E w p q → Presentation E w a t b p D V →
    ∀ A T S, Decorated E w a t k p A T →
      Solution E w k p A T D V p S → hasWin E w a t b p

end PC2D1.FND06.Erasure.Expected
