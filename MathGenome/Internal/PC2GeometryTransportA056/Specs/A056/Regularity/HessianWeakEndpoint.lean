import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.HessianMultiplier

open MeasureTheory
open scoped ContDiff
namespace A056.HessianWeakEndpoint
open HessianMultiplier

def weakEndpoint : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (j k : Fin m) (g : E m → ℂ),
    ContDiff ℝ ∞ g → HasCompactSupport g → ∀ t : ℝ, 0 < t →
      volume {x | t < ‖w j k g x‖} ≤ ENNReal.ofReal (C / t) * eLpNorm g 1 volume

end A056.HessianWeakEndpoint
