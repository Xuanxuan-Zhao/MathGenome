import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Variation

open MeasureTheory
namespace JointAnalysis.AN03.C03_12

/-- The Radon–Nikodym property for a Banach space in universe `v`,
tested on all finite measure spaces in universe `u`. For complex spaces
the Bochner integral uses the underlying real normed space. -/
def RNP.{v,u} (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (m : VectorMeasure X E), Variation.BoundedVariation m →
    Variation.AbsolutelyContinuous m μ →
    ∃ f : X → E, Integrable f μ ∧
      ∀ A : Set X, MeasurableSet A → m A = ∫ x in A, f x ∂μ

end JointAnalysis.AN03.C03_12
