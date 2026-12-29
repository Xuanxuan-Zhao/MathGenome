import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Convex.Function

namespace A056.OTPotentialChordSpec

def potentialChord : Prop :=
  ∀ {d : ℕ} (V : E d → ℝ) (K : ℝ),
    ConvexOn ℝ Set.univ (fun z => V z - K / 2 * ‖z‖ ^ 2) →
    ∀ (x y : E d) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      V ((1 - t) • x + t • y) ≤
        (1 - t) * V x + t * V y - K / 2 * t * (1 - t) * ‖x - y‖ ^ 2

end A056.OTPotentialChordSpec
