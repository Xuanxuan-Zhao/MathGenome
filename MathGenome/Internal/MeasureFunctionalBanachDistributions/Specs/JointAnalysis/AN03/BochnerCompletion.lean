import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_01

open MeasureTheory
open scoped ENNReal
universe u v
namespace Specs.JointAnalysis.AN03.BochnerCompletion

def classes : Prop :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E),
    (AEStronglyMeasurable f μ ↔
      AEStronglyMeasurable[inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ))] f μ.completion) ∧
    (∀ g : X → E, f =ᵐ[μ] g ↔ f =ᵐ[μ.completion] g) ∧
    (∀ p : ℝ≥0∞, eLpNorm f p μ = eLpNorm f p μ.completion) ∧
    (Integrable f μ ↔ Integrable (f : NullMeasurableSpace X μ → E) μ.completion) ∧
    (D01_01.BochnerIntegrableValue μ f ↔ D01_01.BochnerIntegrableValue μ.completion f)

def setIntegral_eq : Prop :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (f : X → E),
    AEStronglyMeasurable f μ → ∀ A : Set X, MeasurableSet A →
      (∫ x in A, f x ∂μ) = ∫ x in (A : Set (NullMeasurableSpace X μ)), f x ∂μ.completion

end Specs.JointAnalysis.AN03.BochnerCompletion
