import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.WindowDefs

open Filter
open scoped Topology

namespace OrdinaryV89.LogProductSpec

/-- Piecewise orthogonality implies logarithmic orthogonality uniformly in the
initial point and in the upper cutoff of the half-open window. -/
def logProductStatement.{u} : Prop :=
  ∀ (B : ArithmeticSequence), OneBounded B → M.{u} B →
    ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (f : C(Y, ℂ)) (a : ArithmeticSequence), BoundedPeriodic a →
        Tendsto (fun p : ℝ × ℝ =>
          ⨆ y : Y, ‖logAverage p.1 p.2 (fun n => B n * a n * f ((T^[n]) y))‖)
          logWindows (𝓝 0)

end OrdinaryV89.LogProductSpec
