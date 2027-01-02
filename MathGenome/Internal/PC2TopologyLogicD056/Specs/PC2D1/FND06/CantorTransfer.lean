import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Projective

namespace PC2D1.FND06.CantorTransfer.Expected
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Projective Set
universe u

def borel_copy : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X}, sigma 2 A →
    ∃ f : X → Baire, MeasurableEmbedding f ∧ MeasurableSet (range f) ∧ sigma 2 (f '' A)

def transfer : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} {f : X → Baire}, MeasurableEmbedding f →
    ∀ g : Cantor → Baire, Topology.IsEmbedding g → range g ⊆ f '' A →
    ∃ h : Cantor → X, Topology.IsEmbedding h ∧ range h ⊆ A

end PC2D1.FND06.CantorTransfer.Expected
