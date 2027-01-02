import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Reduction
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankRefinement
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClosedStability

namespace PC2D1.FND06.Difference
open Ordinal Set BorelLevels
universe u v
variable {X : Type u} [TopologicalSpace X]

def Hierarchy (ξ : Ordinal.{0}) (A : Set X) : Prop :=
  ∃ θ : Ordinal.{u}, θ < ω₁ ∧ ∃ F H : Iio θ → Set X,
    (∀ i, Multiplicative ξ (F i) ∧ Multiplicative ξ (H i) ∧ H i ⊆ F i) ∧
    (∀ i j, i < j → F j ⊆ H i) ∧ A = ⋃ i, F i \ H i

/-- Even length in blocks of two. L i and U i are the tests at 2*i and 2*i+1.
Only the second position of each block is counted. -/
def OddEntries (ξ : Ordinal.{0}) (A : Set X) : Prop :=
  ∃ θ : Ordinal.{u}, θ < ω₁ ∧ ∃ L U : Iio θ → Set X,
    (∀ i, Additive ξ (L i) ∧ Additive ξ (U i) ∧ L i ⊆ U i) ∧
    (∀ i j, i < j → U i ⊆ L j) ∧
    ∀ x, x ∈ A ↔ ∃ i, x ∈ U i ∧ x ∉ L i ∧ ∀ j < i, x ∉ U j

namespace Expected
def parity : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (ξ : Ordinal.{0}) (A : Set X),
    Hierarchy ξ A ↔ OddEntries ξ A

/-- Includes either parity and any length, using the selected first-entry indices. -/
def selected : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {ξ : Ordinal.{0}}, 1 ≤ ξ → ∀ θ : Ordinal.{u}, θ < ω₁ →
    ∀ T : Iio θ → Set X, Monotone T → (∀ i, Additive ξ (T i)) →
    ∀ S : Set (Iio θ), Hierarchy ξ {x | ∃ i ∈ S, x ∈ T i ∧ ∀ j < i, x ∉ T j}

def result : Prop :=
  Reduction.Expected.higher.{u,v} ∧ Reduction.Expected.levelOne.{u,v} ∧
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {ξ : Ordinal.{0}},
    1 ≤ ξ → ξ < ω₁ → ∀ A : Set X, Hierarchy ξ A ↔ Ambiguous (ξ + 1) A
end Expected
end PC2D1.FND06.Difference
