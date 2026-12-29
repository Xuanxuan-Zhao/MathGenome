import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_02
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set A056.OT
namespace A056.Transport.IntervalSpec

/-- Necessity in AN20-D03-03. Both derivatives are taken within the closed interval. -/
def intervalConverse : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (V : ℝ → ℝ), ContDiffOn ℝ 2 V (Icc a b) →
    ∀ (K : ℝ) (m : ProbabilityMeasure (Icc a b)),
    m.toMeasure = weightedVolume (fun x : Icc a b => V x) →
    WeakCDInfinity K m →
    ∀ x ∈ Icc a b, K ≤ derivWithin (derivWithin V (Icc a b)) (Icc a b) x

end A056.Transport.IntervalSpec
