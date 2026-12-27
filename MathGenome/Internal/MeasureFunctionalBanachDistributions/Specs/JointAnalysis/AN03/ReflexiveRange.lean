import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.ReflexiveMeasureRange

open MeasureTheory Set TopologicalSpace
open ExpandedFA.P1.C04CanonicalMap.Spec ExpandedFA.PartIV.ReflexiveMeasureRangeSpec
open Specs.JointAnalysis.AN03.Variation

universe u v
namespace Specs.JointAnalysis.AN03.ReflexiveRange

def compactRange : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] {X : Type u} {E : Type v}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    Function.Surjective (CanonicalEvaluationValue 𝕜 E) →
    ∀ m : VectorMeasure X E, BoundedVariationValue m → IsCompact (closure (range m))

def separableSpan : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] {X : Type u} {E : Type v}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    Function.Surjective (CanonicalEvaluationValue 𝕜 E) →
    ∀ m : VectorMeasure X E, BoundedVariationValue m →
      SeparableSpace (rangeSpan 𝕜 m) ∧ CompleteSpace (rangeSpan 𝕜 m) ∧
      Function.Surjective (CanonicalEvaluationValue 𝕜 (rangeSpan 𝕜 m))

end Specs.JointAnalysis.AN03.ReflexiveRange
