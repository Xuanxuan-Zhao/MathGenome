import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_09

universe u
namespace PC2D1.FND06.Erasure
open JointFoundations.FND02 InternalPlays.Meaning

def Expected.uniform : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ k w a t b p q D V, Core.measurableCardinal E k → game E w a t b →
    alternates E w p → alternates E w q → opposite E w p q →
    Presentation E w a t b p D V →
    ∀ A T S U, Core.sizeBelow E t k → Core.normalMeasure E k U →
    Decorated E w a t k p A T → strategy E w A T q S →
    ∃ B, E B U ∧ Stable E w a t p q D V S B

end PC2D1.FND06.Erasure
