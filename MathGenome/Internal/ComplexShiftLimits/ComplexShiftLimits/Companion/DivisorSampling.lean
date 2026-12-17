import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorSampling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineConditionalHits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineThinning
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Thinning

open Filter OrdinaryV89

namespace ComplexShiftLimits.Companion.DivisorSampling

universe u

theorem balancedPartitions : DivisorSamplingSpec.balancedPartitions :=
  ShiftLimits.Coding.Thinning.balancedPartitions

theorem extraFactors : DivisorSamplingSpec.extraFactors :=
  ShiftLimits.Coding.Thinning.extraFactors

theorem pullGate : DivisorSamplingSpec.pullGate :=
  ShiftLimits.Coding.Thinning.pullGate

open AffineCentreSpec AffineGroupsSpec in
theorem conditionalEstimates : DivisorSamplingSpec.conditionalEstimates := by
  intro lambda r hlam hr readings partitions hgroups ε hε
  obtain ⟨δ, hδ, huniform⟩ :=
    AffineConditionalHits.uniformEstimates lambda r readings hlam hr ε hε
  have hclose : ∀ᶠ Y in atTop,
      ∀ i, |reciprocalSum ((partitions Y).groups i) - beta lambda r| < δ :=
    eventually_all.mpr fun i => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hgroups i) δ hδ
  filter_upwards [huniform, hclose] with Y hY hcloseY
  intro P K b c T₀ z E N hpos hN
  exact (hY (partitions Y) hcloseY T₀ z hpos hN).2

theorem badCentres : DivisorSamplingSpec.badCentres :=
  ShiftLimits.Coding.Thinning.badCentres

theorem samplingLaws : DivisorSamplingSpec.samplingLaws.{u} :=
  AffineThinning.samplingLaws

theorem fixedObservable : DivisorSamplingSpec.fixedObservable.{u} :=
  ShiftLimits.Coding.Thinning.fixedObservable

theorem varyingGate : DivisorSamplingSpec.varyingGate.{u} :=
  ShiftLimits.Coding.Thinning.varyingGate

end ComplexShiftLimits.Companion.DivisorSampling
