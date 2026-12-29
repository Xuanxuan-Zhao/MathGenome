import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalConverse

open MeasureTheory Set A056.OT
namespace A056.Transport.IntervalSpec

/-- AN-20, Theorem 3.4.3, with one-sided derivatives at the endpoints. -/
def weightedInterval : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (V : ℝ → ℝ), ContDiffOn ℝ 2 V (Icc a b) →
    ∀ (K : ℝ) (m : ProbabilityMeasure (Icc a b)),
    m.toMeasure = weightedVolume (fun x : Icc a b => V x) →
    (WeakCDInfinity K m ↔
      ∀ x ∈ Icc a b, K ≤ derivWithin (derivWithin V (Icc a b)) (Icc a b) x)

end A056.Transport.IntervalSpec
