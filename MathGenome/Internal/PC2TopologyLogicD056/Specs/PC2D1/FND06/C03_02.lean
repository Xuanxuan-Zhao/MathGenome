import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.C03_02.Expected
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic
universe u v

def closed_witness : Prop :=
  ∀ {X : Type u} {Z : Type v} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Z] [PolishSpace Z] (F : Set (X × Z)), IsClosed F →
    ¬ (Prod.fst '' F).Countable →
    ∃ f : Cantor → F, Continuous f ∧ Function.Injective (fun x => (f x).val.1)

def analytic_contains_cantor : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : Set X},
    analytic A → ¬ A.Countable →
    ∃ f : Cantor → X, Topology.IsEmbedding f ∧ Set.range f ⊆ A

def countable_singleton : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [Countable X]
    (x : X), MeasurableSet ({x} : Set X)

def isomorphic_iff_equinumerous : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y],
    Nonempty (X ≃ᵐ Y) ↔ Nonempty (X ≃ Y)

end PC2D1.FND06.C03_02.Expected
