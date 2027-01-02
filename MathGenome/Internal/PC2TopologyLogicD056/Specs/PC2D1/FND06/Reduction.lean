import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelLevels
import Mathlib.Topology.InductiveDimension.Classes

namespace PC2D1.FND06.Reduction.Expected
open Ordinal TopologicalSpace PC2D1.FND06.BorelLevels
universe u v

def reduction (X : Type u) [TopologicalSpace X] (ξ : Ordinal.{0}) : Prop :=
  ∀ {ι : Type v} [Countable ι] (a : ι → Set X), (∀ i, Additive ξ (a i)) →
    ∃ b : ι → Set X, (∀ i, Additive ξ (b i)) ∧ (∀ i, b i ⊆ a i) ∧
      Pairwise (fun i j => Disjoint (b i) (b j)) ∧ (⋃ i, b i) = ⋃ i, a i

def enlargement (X : Type u) [TopologicalSpace X] (ξ : Ordinal.{0}) : Prop :=
  ∀ {ι : Type v} [Countable ι] (a : ι → Set X), (∀ i, Multiplicative ξ (a i)) →
    (⋂ i, a i) = ∅ → ∃ b : ι → Set X, (∀ i, Multiplicative ξ (b i)) ∧
      (∀ i, a i ⊆ b i) ∧ ∀ x : X, ∃! i, x ∉ b i

def higher : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {ξ : Ordinal.{0}},
    1 < ξ → ξ < ω₁ → reduction.{u,v} X ξ ∧ enlargement.{u,v} X ξ

def levelOne : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X],
    reduction.{u,v} X 1 ∧ enlargement.{u,v} X 1

end PC2D1.FND06.Reduction.Expected
