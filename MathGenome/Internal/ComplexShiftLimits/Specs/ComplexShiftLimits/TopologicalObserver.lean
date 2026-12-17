import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

open Set Function

namespace ComplexShiftLimits.TopologicalObserverSpec

/-- A continuous observation of a zero-topological-entropy orbit has zero process
entropy in every ordinary shift limit. -/
def ordinaryObserverZeroStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y), Continuous T → Dynamics.coverEntropy T univ = 0 →
    ∀ (φ : Y → ℂ), Continuous φ → ∀ (y : Y)
      (N : ℕ → ShiftSpec.Positive) (μ : ShiftSpec.ProcessLaw ℂ),
      ShiftSpec.IsOrdinaryShiftLimitAlong (fun n => φ (T^[ (n : ℕ) ] y)) N μ →
        EntropySpec.processEntropy μ = 0

end ComplexShiftLimits.TopologicalObserverSpec
