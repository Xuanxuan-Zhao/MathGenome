import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory
noncomputable section
namespace A056.OT
universe u

def BLProb (X : Type u) [MeasurableSpace X] := ProbabilityMeasure X

def blEquiv (X : Type u) [MeasurableSpace X] : BLProb X ≃ ProbabilityMeasure X :=
  Equiv.refl _

def blDist {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ ν : ProbabilityMeasure X) : ℝ :=
  ⨆ f : {f : X → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f},
    |(∫ x, f.val x ∂(μ : Measure X)) - ∫ x, f.val x ∂(ν : Measure X)|

namespace Spec

def blDistType := ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X],
  ProbabilityMeasure X → ProbabilityMeasure X → ℝ

def blMetrizes : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X],
    ∃ _m : MetricSpace (BLProb X),
      (∀ μ ν : BLProb X, dist μ ν = blDist (blEquiv X μ) (blEquiv X ν)) ∧
      Continuous (blEquiv X) ∧ Continuous (blEquiv X).symm

def bl_le_wp_two : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Pp X 2 (by norm_num)), blDist μ.law ν.law ≤ Wp μ ν

end Spec
end A056.OT
