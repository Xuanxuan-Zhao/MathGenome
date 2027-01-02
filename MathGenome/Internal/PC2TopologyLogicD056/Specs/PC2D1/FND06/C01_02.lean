import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces

namespace PC2D1.FND06.C01_02.Expected
open PC2D1.FND05.SequenceTrees
universe u

def standardBorel_trace_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (s : Set X),
    StandardBorelSpace s ↔ MeasurableSet s

def cantor_embedding : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X],
    ∃ f : X → Cantor, MeasurableEmbedding f ∧ MeasurableSet (Set.range f) ∧
      ∃ e : X ≃ᵐ Set.range f, ∀ x, (e x).val = f x

end PC2D1.FND06.C01_02.Expected
