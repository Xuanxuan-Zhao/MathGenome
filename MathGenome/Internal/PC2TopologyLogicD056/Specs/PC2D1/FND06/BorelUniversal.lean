import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelLevels
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces

namespace PC2D1.FND06.BorelUniversal.Expected
open Ordinal TopologicalSpace Spaces PC2D1.FND05.SequenceTrees
universe u

def universal : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [MetrizableSpace X]
    (ξ : Ordinal.{0}), 1 ≤ ξ → ξ < ω₁ →
    (∃ U : Set (Cantor × X), BorelLevels.Additive ξ U ∧
      ∀ s : Set X, BorelLevels.Additive ξ s ↔ ∃ c, sectionAt U c = s) ∧
    (∃ V : Set (Cantor × X), BorelLevels.Multiplicative ξ V ∧
      ∀ s : Set X, BorelLevels.Multiplicative ξ s ↔ ∃ c, sectionAt V c = s)

end PC2D1.FND06.BorelUniversal.Expected
