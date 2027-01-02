import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelLevels

namespace PC2D1.FND06.C01_08.Expected
open Ordinal BorelLevels TopologicalSpace
universe u v

def complete_iff : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y] [ZeroDimensionalSpace Y]
    (ξ : Ordinal.{0}), 1 ≤ ξ → ξ < ω₁ → ∀ B : Set Y, Additive ξ B →
    ((∀ (X : Type v) [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X],
      ∀ A : Set X, Additive ξ A → ∃ f : X → Y, Continuous f ∧ A = f ⁻¹' B) ↔
      ¬ Multiplicative ξ B)

end PC2D1.FND06.C01_08.Expected
