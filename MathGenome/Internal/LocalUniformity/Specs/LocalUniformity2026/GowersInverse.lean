import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData

namespace LocalUniformity.GowersInverseSpec

/-- The interval inverse theorem, with one exponent for each fixed order. -/
def inverseStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j → InvRankDataSpec.InverseAtOrder.{0,0} j

end LocalUniformity.GowersInverseSpec
