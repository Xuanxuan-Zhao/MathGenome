import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakLimits

namespace PC2D1.FND06.WeakReservoir
open JointFoundations.FND02 WeakOpen WeakBounds
open JointFoundations.FND02.Core (graphOn graphValue setIncl)

structure Reservoir {M : Type} (E : M → M → Prop) (w t D l A B q b R S : M) : Prop where
  starts : graphOn E A D
  ends : graphOn E B D
  levels : ∀ i d r, graphValue E A i d → graphValue E B i r →
    setIncl E t d ∧ setIncl E w d ∧ setIncl E D d ∧ Block E d r ∧ setIncl E r q ∧
    ∀ j s, graphValue E l i j → graphValue E B j s → setIncl E s d
  spare : Block E q b ∧ Block E b R ∧ Block E R S

def Expected.build : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w t D l K, Core.satisfies E (WeakTheory.omega w) id →
    Core.satisfies E (WeakCodes.supply w t) id →
    Core.satisfies E (WeakTheory.tree w w D) id →
    WO E D l → Inj E D w K → ∃ A B q b R S, Reservoir E w t D l A B q b R S
end PC2D1.FND06.WeakReservoir
