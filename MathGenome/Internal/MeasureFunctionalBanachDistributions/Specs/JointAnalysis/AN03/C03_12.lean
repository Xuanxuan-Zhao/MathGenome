import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_01

open MeasureTheory
namespace Specs.JointAnalysis.AN03.C03_12

def RNPType.{v} :=
  ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], Prop

def RNPValue.{v,u} (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (m : VectorMeasure X E), Variation.BoundedVariationValue m →
    Variation.AbsolutelyContinuousValue m μ →
    ∃ f : X → E, Integrable f μ ∧
      ∀ A : Set X, MeasurableSet A → m A = ∫ x in A, f x ∂μ

end Specs.JointAnalysis.AN03.C03_12
