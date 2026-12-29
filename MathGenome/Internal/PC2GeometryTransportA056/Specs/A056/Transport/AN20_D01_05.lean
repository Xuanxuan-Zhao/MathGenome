import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalMap
import Mathlib.Topology.MetricSpace.Holder

open MeasureTheory Set
open scoped NNReal
namespace A056.OT.IntervalMap

def Spec.intervalRegularity : Prop :=
  ∀ {μ ν : ProbabilityMeasure ℝ} {f g : ℝ → ℝ} {a b c d m M n N : ℝ},
  Density μ f a b m M → Density ν g c d n N →
  ∃ T u : ℝ → ℝ,
    (∀ x, cumulative ν (T x) = cumulative μ x) ∧
    BijOn T (Icc a b) (Icc c d) ∧ StrictMonoOn T (Icc a b) ∧
    (∀ x ≤ a, T x = c) ∧ (∀ x ≥ b, T x = d) ∧
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      m / N * |y - x| ≤ |T y - T x| ∧ |T y - T x| ≤ M / n * |y - x|) ∧
    ConvexOn ℝ univ u ∧ (∀ x, HasDerivAt u (T x) x) ∧
    (let cost : ℝ × ℝ → EReal := fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)
     IsOptimalMap cost μ ν T ∧
     ∀ S, IsOptimalMap cost μ ν S → S =ᵐ[(μ : Measure ℝ)] T) ∧
    ∀ β A B : ℝ≥0, 0 < β → β ≤ 1 →
      HolderOnWith A β f (Icc a b) → HolderOnWith B β g (Icc c d) →
      let D := fun x => f x / g (T x)
      (∀ x ∈ Icc a b, HasDerivWithinAt T (D x) (Icc a b) x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt T (D x) x) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |D x - D y| ≤ K * |x - y| ^ (β : ℝ)

end A056.OT.IntervalMap
