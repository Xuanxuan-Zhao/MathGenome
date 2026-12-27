import MathGenome.Internal.RealAnalysis.Specs.D11.Ch13.RegularMeasureDifferentiation

noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace Specs.JointAnalysis.AN03.LocalDecomposition
open _root_.D11.Ch03 _root_.D11.Ch13.RegularMeasureDifferentiation
open _root_.D11.Ch13.MeasureDifferentiation _root_.D11.Ch14.ScalarInterfaces
open Specs.D11.Ch03.LebesgueMeasures Specs.D11.Ch14.ExtendedSignedVariant
open Specs.D11.Ch15.LebesgueRNSigmaFiniteSigned
open Specs.D11.Ch13.AveragesMaximalDefinition

-- These include the Borel decompositions and simultaneous exceptional sets.
def positive : Prop := Specs.D11.Ch13.RegularMeasureDifferentiation.positive_differentiation
def signed : Prop := Specs.D11.Ch13.RegularMeasureDifferentiation.signed_differentiation
def complex : Prop := Specs.D11.Ch13.RegularMeasureDifferentiation.complex_differentiation

/-- No sigma-finiteness of the chosen parts or local integrability of the
representative is required as input. -/
def signed_given : Prop :=
  ∀ {n : ℕ} [NeZero n] (ν a s : ExtendedSignedMeasure (Point n))
    [IsFiniteMeasureOnCompacts (variation_value ν)] [Measure.OuterRegular (variation_value ν)],
    (∀ E, ν.value E = a.value E + s.value E) →
    variation_value a ≪ volume → variation_value s ⟂ₘ volume →
    ∀ (f g : Point n → ℝ), Density volume a f →
    @Measurable _ _ (lebesgueSpace_value n) _ g → f =ᵐ[lebesgue_value n] g →
    IsFiniteMeasureOnCompacts (variation_value a) ∧
    IsFiniteMeasureOnCompacts (variation_value s) ∧
    locallyIntegrable_value g ∧ SignedLocallyFinite ν ∧ SignedLocallyFinite s ∧
    ∃ N : Set (Point n), MeasurableSet[lebesgueSpace_value n] N ∧ lebesgue_value n N = 0 ∧
      ∀ x ∉ N, DensityLebesguePoint g x ∧
        Tendsto (fun r => measureRatio (variation_value s) (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ScalarNiceLimit (signedValue ν) (g x) x ∧ ScalarNiceLimit (signedValue s) 0 x

/-- Any complex decomposition with its L¹ density, including completed representatives. -/
def complex_given : Prop :=
  ∀ {n : ℕ} [NeZero n] (ν a s : ComplexMeasure (Point n))
    [IsFiniteMeasureOnCompacts ν.variation] [Measure.OuterRegular ν.variation],
    ν = a + s → a.variation ≪ volume → s.variation ⟂ₘ volume →
    ∀ (g : Point n → ℂ), @Measurable _ _ (lebesgueSpace_value n) _ g →
    Integrable g (lebesgue_value n) →
    (∀ E, MeasurableSet E → a E = ∫ y in E, g y ∂lebesgue_value n) →
    IsFiniteMeasure s.variation ∧ locallyIntegrable_value g ∧
    ∃ N : Set (Point n), MeasurableSet[lebesgueSpace_value n] N ∧ lebesgue_value n N = 0 ∧
      ∀ x ∉ N, DensityLebesguePoint g x ∧
        Tendsto (fun r => measureRatio s.variation (ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ScalarNiceLimit (fun E => ν E) (g x) x ∧ ScalarNiceLimit (fun E => s E) 0 x

end Specs.JointAnalysis.AN03.LocalDecomposition
