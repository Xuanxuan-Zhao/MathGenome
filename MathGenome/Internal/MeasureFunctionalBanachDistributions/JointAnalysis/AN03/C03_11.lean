import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Variation
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.VectorMeasureVariation

open MeasureTheory Set
universe u v
namespace JointAnalysis.AN03.C03_11

open ExpandedFA.PartIV ExpandedFA.FunctionSpaces

private theorem toDensity {X : Type u} {E : Type v} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E}
    (hf : D01_01.BochnerIntegrable μ f) : BochnerDefinitionsSpec.BochnerIntegrableValue μ f := by
  obtain ⟨s, hs, ht⟩ := hf.2
  exact ⟨s, fun n => (D01_01.simple_iff μ (s n)).mp (hs n), ht⟩

theorem density_properties :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (f : X → E),
    D01_01.BochnerIntegrable μ f →
    (∀ A, MeasurableSet A → μ.withDensityᵥ f A = ∫ x in A, f x ∂μ) ∧
    Variation.OrderedAdditive (μ.withDensityᵥ f) ∧
    Variation.BoundedVariation (μ.withDensityᵥ f) ∧
    Variation.AbsolutelyContinuous (μ.withDensityᵥ f) μ ∧
    (∀ A, MeasurableSet A →
      (μ.withDensityᵥ f).variation A = ∫⁻ x in A, ‖f x‖ₑ ∂μ ∧
      (μ.withDensityᵥ f).variation.real A = ∫ x in A, ‖f x‖ ∂μ) ∧
    IsCompact (closure ((μ.withDensityᵥ f) '' {A | MeasurableSet A})) := by
  intro X E _ _ _ _ μ f hf
  have h := toDensity hf
  refine ⟨densityMeasure_apply μ f h, ?_, ?_, densityMeasure_absolutelyContinuous μ f h,
    densityMeasure_variation_apply μ f h, ?_⟩
  · intro A ha hd
    exact (densityMeasure_countable μ f A h ha hd).tendsto_sum_nat
  · exact (densityMeasure_variation_finite μ f h).measure_univ_lt_top
  · apply (densityMeasure_compactRange μ f h).of_isClosed_subset isClosed_closure
    exact closure_mono (image_subset_range _ _)

theorem density_eq_iff :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (f g : X → E),
    D01_01.BochnerIntegrable μ f → D01_01.BochnerIntegrable μ g →
    (μ.withDensityᵥ f = μ.withDensityᵥ g ↔ f =ᵐ[μ] g) := by
  intro X E _ _ _ _ μ f g hf hg
  exact ((bochnerIntegrable_identification μ f).mp (toDensity hf)).withDensityᵥ_eq_iff
    ((bochnerIntegrable_identification μ g).mp (toDensity hg))

end JointAnalysis.AN03.C03_11
