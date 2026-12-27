import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.VectorImage
import Mathlib.Analysis.Normed.Lp.lpSpace

open MeasureTheory Set
universe u v w z
namespace Specs.JointAnalysis.AN03.CoordinateVariation

def sum_le : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {I : Type w} {E : I → Type z} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    (m : VectorMeasure X (lp E 1)), Variation.BoundedVariationValue m →
    ∀ F : Finset I,
    (∑ i ∈ F, (VectorMeasure.mapRangeL (lp.evalCLM 𝕜 E 1 i) m).variation univ) ≤
      m.variation univ

end Specs.JointAnalysis.AN03.CoordinateVariation
