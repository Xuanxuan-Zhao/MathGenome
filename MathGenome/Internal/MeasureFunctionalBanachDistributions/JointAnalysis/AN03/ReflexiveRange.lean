import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Variation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ReflexiveRange
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.ReflexiveMeasureRange

open MeasureTheory Set TopologicalSpace
open ExpandedFA.P1.C04CanonicalMap.Spec ExpandedFA.PartIV.ReflexiveMeasureRangeSpec

universe u v
namespace JointAnalysis.AN03.ReflexiveRange

variable (𝕜 : Type) [RCLike 𝕜] {X : Type u} {E : Type v}
  [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- The range includes only measurable values since off the sigma-algebra
the value is zero, already attained on the empty set. -/
theorem compactRange (hE : Function.Surjective (CanonicalEvaluationValue 𝕜 E))
    (m : VectorMeasure X E) (hm : Variation.BoundedVariation m) :
    IsCompact (closure (range m)) :=
  ExpandedFA.PartIV.reflexive_measure_compactRange 𝕜 hE m hm

theorem separableSpan (hE : Function.Surjective (CanonicalEvaluationValue 𝕜 E))
    (m : VectorMeasure X E) (hm : Variation.BoundedVariation m) :
    SeparableSpace (rangeSpan 𝕜 m) ∧ CompleteSpace (rangeSpan 𝕜 m) ∧
    Function.Surjective (CanonicalEvaluationValue 𝕜 (rangeSpan 𝕜 m)) :=
  ExpandedFA.PartIV.reflexive_measure_separableSpan 𝕜 hE m hm

end JointAnalysis.AN03.ReflexiveRange
