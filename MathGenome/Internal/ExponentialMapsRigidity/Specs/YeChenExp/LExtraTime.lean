import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L232
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter Function MeasureTheory Set

namespace Specs.YeChenExp.LExtraTime

open LEntries Limits Scales

/-- The orbit bound (23.8) through first entry and an additional effective time.
The lower bound is stated at every time in the finite range, including zero. -/
def firstEntryExtraTime_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ i ∈ effectiveTimes c U r, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ n in freeFilter U, ∀ x ∈ E,
          Metric.infDist (rescaledFirstEntry c r α n x) (entrySupport ν) < δ →
          ∀ k ≤ orbitFirstEntryTime c r α n x + i n,
            α - ε ≤ ‖(Exp.f c)^[k] x‖ / r n

end Specs.YeChenExp.LExtraTime
