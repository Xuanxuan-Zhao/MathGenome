import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LatticePoints
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CompactSubspace

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology
open JointFoundations.FND07.Points JointFoundations.FND07.Cube

namespace Specs.JointFoundations.FND07.Points

def cubeConstraints_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B D Y W K, cubeData E B D Y W K →
    (∀ x, E x B → ∀ u, E u D →
      ∃ A, isClopen E Y W A ∧ ∀ f, E f A ↔ E f Y ∧ graphValue E f x u) ∧
    ∀ x y z, E x B → E y B → E z B → ∀ op,
      ∃ A, isClopen E Y W A ∧ ∀ f, E f A ↔ E f Y ∧
        ∀ u v t, graphValue E f x u → graphValue E f y v → graphValue E f z t →
          boolBinaryValue E op u v t

def spectrumCompact_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  booleanPrimeIdealPrinciple E → ∀ B b a m j, boolDistribLattice E B b a m j →
  ∀ X R S T, spectrum E B b a m j X R S T →
    isCompact E X T ∧ ∀ D l h r s, twoChain E D l h r s →
    ∃ Y W K C Q g, cubeData E B D Y W K ∧ isCompact E Y W ∧
      (∀ f, E f C ↔ boundedLatticeMap E B b a m j D l h r s f) ∧
      isClosed E Y W C ∧ isSubspace E Y W C Q ∧ isCompact E C Q ∧
      graphOn E g X ∧
      (∀ F f, graphValue E g F f ↔ E F X ∧ membershipTruthMap E B F l h f) ∧
      (∀ f, E f C ↔ ∃! F, graphValue E g F f) ∧
      ∀ U, E U T ↔ ∃ V, E V Q ∧ preimage E X g V U

end Specs.JointFoundations.FND07.Points
