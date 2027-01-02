import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelLevels
import Mathlib.Topology.MetricSpace.Polish

namespace PC2D1.FND06.RankRefinement.Expected
open Ordinal BorelLevels
universe u

def refine : Prop :=
  ∀ {X : Type u} [t : TopologicalSpace X] [PolishSpace X] {ξ : Ordinal.{0}},
    1 ≤ ξ → ξ < ω₁ → ∀ S : Set (Set X), S.Countable → (∀ s ∈ S, Additive ξ s) →
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧
      (∀ s ∈ S, @IsOpen X r s) ∧ ∀ s : Set X, @IsOpen X r s → @Additive X t ξ s

end PC2D1.FND06.RankRefinement.Expected
