import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

open MeasureTheory Set
universe u v
namespace Specs.JointAnalysis.AN03.C03_11

def density_properties : Prop :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (f : X → E),
    D01_01.BochnerIntegrableValue μ f →
    (∀ A, MeasurableSet A → μ.withDensityᵥ f A = ∫ x in A, f x ∂μ) ∧
    Variation.OrderedAdditiveValue (μ.withDensityᵥ f) ∧
    Variation.BoundedVariationValue (μ.withDensityᵥ f) ∧
    Variation.AbsolutelyContinuousValue (μ.withDensityᵥ f) μ ∧
    (∀ A, MeasurableSet A →
      (μ.withDensityᵥ f).variation A = ∫⁻ x in A, ‖f x‖ₑ ∂μ ∧
      (μ.withDensityᵥ f).variation.real A = ∫ x in A, ‖f x‖ ∂μ) ∧
    IsCompact (closure ((μ.withDensityᵥ f) '' {A | MeasurableSet A}))

def density_eq_iff : Prop :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (f g : X → E),
    D01_01.BochnerIntegrableValue μ f → D01_01.BochnerIntegrableValue μ g →
    (μ.withDensityᵥ f = μ.withDensityᵥ g ↔ f =ᵐ[μ] g)

end Specs.JointAnalysis.AN03.C03_11
