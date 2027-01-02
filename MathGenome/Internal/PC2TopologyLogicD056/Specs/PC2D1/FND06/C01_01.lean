import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces

namespace PC2D1.FND06.C01_01.Expected
open FND05.SequenceTrees TopologicalSpace
universe u v

def polish_product : Prop :=
  ∀ (ι : Type u) [Countable ι] (X : ι → Type v) [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)], PolishSpace (∀ i, X i)

def polish_subspace_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (s : Set X),
    PolishSpace s ↔ IsGδ s

def baire_surjection : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Nonempty X],
    ∃ f : Baire → X, Continuous f ∧ Function.Surjective f

def closed_baire_model : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X],
    ∃ s : Set Baire, IsClosed s ∧ Nonempty (X ≃ₜ s)

end PC2D1.FND06.C01_01.Expected
