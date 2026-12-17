import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CombinationPhase
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions

open Filter Bornology
open scoped Topology

namespace ComplexShiftLimits.Specs

/-- The oscillatory integral tends to zero as the maximum absolute coefficient
tends to infinity. The finite product carries its supremum norm. -/
def combinationIntegralDecayProp : Prop :=
  ∀ K : ℕ, Tendsto (combinationIntegralValue K) (cobounded (Fin (K + 1) → ℝ)) (𝓝 0)

end ComplexShiftLimits.Specs
