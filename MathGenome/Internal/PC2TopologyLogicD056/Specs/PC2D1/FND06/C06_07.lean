import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PerfectGame
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CategoryGame
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_01

namespace PC2D1.FND06.C06_07
open FND05.SequenceTrees GameRules Set TopologicalSpace
universe u

def PerfectSetProperty {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  A.Countable ∨ ∃ f : Cantor → X, Topology.IsEmbedding f ∧ range f ⊆ A

namespace Expected

def splitting : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {B : ℕ → Set X},
    IsTopologicalBasis (range B) → ∀ {F : Set (X × Baire)} {G},
    PerfectGame.Models B F G → Determined G → PerfectSetProperty (Prod.fst '' F)

def category : Prop :=
  ∀ {X : Type u} [MetricSpace X] [PolishSpace X] {B : ℕ → Set X},
    IsTopologicalBasis (range B) → ∀ {F : Set (X × Baire)} {G},
    CategoryGame.Rules B (CategoryGame.localized F) G → Determined G →
    BaireMeasurableSet (Prod.fst '' F)

def closedGames : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {B : ℕ → Set X},
    IsTopologicalBasis (range B) → ∀ {F : Set (X × Baire)}, IsClosed F →
    (∀ G, PerfectGame.Models B F G → IsClosed G.payoff ∧ Determined G) ∧
    (∀ G, CategoryGame.Rules B F G → IsClosed G.payoff ∧ Determined G) ∧
    (∀ G, CategoryGame.Rules B (CategoryGame.localized F) G →
      IsClosed G.payoff ∧ Determined G)

def analytic : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : Set X},
    Analytic.analytic A → PerfectSetProperty A ∧ BaireMeasurableSet A

end Expected
end PC2D1.FND06.C06_07
