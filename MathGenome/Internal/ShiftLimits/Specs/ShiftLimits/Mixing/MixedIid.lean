import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.MixedMean
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process

open Filter

namespace ShiftLimits.Mixing.MixedIidSpec

/-- Each ordinary shift limit of the varying phases is the product of its own
one-site marginal. The marginal is taken from the particular limit law. -/
def iidShiftLimit : Prop :=
  ∀ (g : ℕ → Phase) (N : ℕ → ℕ+) (μ : ProcessSpec.ProcessLaw Circle),
    Phase.PrimeConvergence g →
    Phase.BoundedPrimeDistance (fun j ↦ (N j : ℕ)) g →
    ProcessSpec.IsShiftLimitAlong (fun j ↦ (g j).circleExtend) N μ →
    μ = ProcessSpec.iid (ProcessSpec.marginal 0 μ)

/-- Mixed shift independence, its signed-power form, and its iid consequence. -/
def mixedShiftIndependence : Prop :=
  MixedMeanSpec.mixedMean ∧ MixedMeanSpec.mixedMeanPowers ∧ iidShiftLimit

end ShiftLimits.Mixing.MixedIidSpec
