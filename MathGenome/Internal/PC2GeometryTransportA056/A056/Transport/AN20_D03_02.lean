import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_02
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory
namespace A056.OT

abbrev weakCDInfinity {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (K : ℝ) (m : ProbabilityMeasure X) : Prop :=
  WeakCDInfinity K m

theorem compactMoment : CDSpec.compactMoment := by
  intro X _ _ _ _ μ
  obtain ⟨o⟩ := μ.nonempty
  refine ⟨o, Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)⟩
  simp only [Real.rpow_two]
  exact (continuous_const.dist continuous_id).pow 2

theorem singularEntropy : CDSpec.singularEntropy := by
  intro X _ μ m h
  exact if_neg h

end A056.OT
