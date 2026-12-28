import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PriestleyRecovery
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D03_03

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Points
open JointFoundations.FND07 JointFoundations.FND07.Topology

namespace Specs.JointFoundations.FND07.Points

/-- The graph action shared by both functors, with pointwise laws on
arbitrary internal families. The last clause composes first f then g. -/
def pullLaws : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  (∀ X A f p, (∀ x y, graphValue E f x y ↔ E x X ∧ y = x) →
    familyOn E X A →
    (∀ V U, graphValue E p V U ↔ E V A ∧ Topology.preimage E X f V U) →
    ∀ V U, graphValue E p V U ↔ E V A ∧ U = V) ∧
  ∀ X Y B C f g h p q r,
    (∀ x y, graphValue E f x y → E y Y) →
    (∀ x z, graphValue E h x z ↔ ∃ y, graphValue E f x y ∧ graphValue E g y z) →
    (∀ V U, graphValue E p V U ↔ E V B ∧ Topology.preimage E X f V U) →
    graphOn E q C → (∀ V U, graphValue E q V U → E U B) →
    (∀ V U, graphValue E q V U ↔ E V C ∧ Topology.preimage E Y g V U) →
    (∀ V U, graphValue E r V U ↔ E V C ∧ Topology.preimage E X h V U) →
    ∀ V U, graphValue E r V U ↔ ∃ W, graphValue E q V W ∧ graphValue E p W U

/-- The last clause computes the naturality square on hats. -/
def spectrumAction : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j C d c n k X R S T Y Q D W f,
    boolDistribLattice E B b a m j → boolDistribLattice E C d c n k →
    spectrum E B b a m j X R S T → spectrum E C d c n k Y Q D W →
    boundedLatticeMap E B b a m j C d c n k f →
    ∃ p, isContinuous E Y W X T p ∧
      (∀ F U, graphValue E p F U ↔ E F Y ∧ Topology.preimage E B f F U) ∧
      (∀ F G U V, graphValue E p F U → graphValue E p G V →
        graphValue E Q F G → graphValue E R U V) ∧
      ∀ x y U V, graphValue E f x y → hat E X x U → hat E Y y V →
        Topology.preimage E Y p U V

/-- The last clause computes the naturality square on evaluations. -/
def upsetAction : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T R Y W Q A z i u B b m j f,
    priestley E X T R → priestley E Y W Q →
    upsetLattice E X T R A z i u → upsetLattice E Y W Q B b m j →
    isContinuous E X T Y W f →
    (∀ x t y s, graphValue E f x y → graphValue E f t s →
      graphValue E R x t → graphValue E Q y s) →
    ∃ p, boundedLatticeMap E B b Y m j A z X i u p ∧
      (∀ V U, graphValue E p V U ↔ E V B ∧ Topology.preimage E X f V U) ∧
      ∀ x y F G, graphValue E f x y →
        (∀ U, E U F ↔ E U A ∧ E x U) → (∀ V, E V G ↔ E V B ∧ E y V) →
        Topology.preimage E B p F G

def priestleyDuality_type : Prop :=
  formUpsets_type.{w} ∧ formSpectrum_type.{w} ∧ priestleyRecovery_type.{w} ∧
  priestleyRepresentation_type.{w} ∧ spectrumAction.{w} ∧ upsetAction.{w} ∧ pullLaws.{w}

end Specs.JointFoundations.FND07.Points
