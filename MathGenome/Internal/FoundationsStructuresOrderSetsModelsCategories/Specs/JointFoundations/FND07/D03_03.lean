import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.SpectrumCompact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D03_02

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Points

namespace Specs.JointFoundations.FND07.Points

def priestleyRepresentation_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  booleanPrimeIdealPrinciple E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
    (∃ X R S T, spectrum E B b a m j X R S T) ∧
    ∀ X R S T, spectrum E B b a m j X R S T →
      priestley E X T R ∧ (∃ A z i u, upsetLattice E X T R A z i u) ∧
      ∀ A z i u, upsetLattice E X T R A z i u →
        ∃ f, boundedLatticeMap E B b a m j A z X i u f ∧
          (∀ x U, graphValue E f x U ↔ E x B ∧ hat E X x U) ∧
          (∀ x y U V, graphValue E f x U → graphValue E f y V →
            (boolLE E m x y ↔ incl E U V)) ∧
          ∀ U, E U A ↔ ∃! x, graphValue E f x U

end Specs.JointFoundations.FND07.Points
