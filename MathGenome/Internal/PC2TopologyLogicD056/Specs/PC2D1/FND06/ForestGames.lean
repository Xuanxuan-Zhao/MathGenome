import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForestLabels

namespace PC2D1.FND06.ForestGames.Expected
open ForestLabels

/-- The whole shift admits no Borel labeling avoiding mutual choices
of the same generator at distinct endpoints. -/
def noLabel : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ c : Shift d → Fin d, ¬ Label c

end PC2D1.FND06.ForestGames.Expected
