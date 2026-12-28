import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmImage
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmTruncations

noncomputable section
open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.SpectralMeasure.BorelNormSpectrum MeasureTheory Filter
namespace FourVolumeAnalysis.AN09
universe u w v

abbrev pvmImage : PVMSpec.pvmImageType.{u,w,v} := @PVMSpec.pvmImageValue.{u,w,v}

section
variable {S : Type u} {T : Type w} {H : Type v} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure S H) (f : S → T) (hf : Measurable f)

theorem simpleIntegral_image (a : SimpleFunc T ℂ) :
    (pvmImage E f hf).simpleIntegral a = E.simpleIntegral (a.comp f hf) := by
  classical
  let b := a.comp f hf
  change (∑ z ∈ a.range, z • E (b ⁻¹' {z})) = ∑ z ∈ b.range, z • E (b ⁻¹' {z})
  symm
  refine Finset.sum_subset (a.range_comp_subset_range hf) ?_
  intro z _ hz
  rw [(b.preimage_eq_empty_iff z).mpr hz, E.map_empty, smul_zero]

theorem spectralIntegral_image (g : T → ℂ)
    (hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g) :
    (pvmImage E f hf).spectralIntegral g = E.spectralIntegral (g ∘ f) := by
  obtain ⟨⟨a, ha⟩, hlim⟩ := (boundedIntegral (pvmImage E f hf)).2 g hg
  obtain ⟨C, hC⟩ := hg.2
  have hcomp := ((boundedIntegral E).2 (g ∘ f)
    ⟨hg.1.comp hf, C, fun s => hC (f s)⟩).2 (fun n => (a n).comp f hf) (ha.comp f)
  have h := hlim a ha
  simp_rw [simpleIntegral_image] at h
  exact tendsto_nhds_unique h hcomp
end

theorem pvmImageLaws : PVMSpec.pvmImageLaws.{u,w,v} := by
  intro S T H _ _ _ _ _ E f hf
  refine ⟨?_, spectralIntegral_image E f hf, ?_, ?_⟩
  · intro x
    ext B hB
    rw [Measure.map_apply hf hB, E.diagonalMeasure_apply x _ (hf hB),
      ProjectionValuedMeasure.diagonalMeasure_apply _ x B hB]
  · intro g hg
    have he : PVMSpec.pvmIntegralValue (PVMSpec.pvmImageValue E f hf) g = PVMSpec.pvmIntegralValue E (g ∘ f) := by
      apply congrArg limitOperator
      funext n
      exact spectralIntegral_image E f hf _ (boundedMeasurable_truncation hg n)
    refine ⟨he, ?_⟩
    rw [he]
    exact (truncationLaws E _ (hg.comp hf)).1
  · rintro k hk ⟨N, hN, hz, he⟩ B hB
    change E (f ⁻¹' B) = E (k ⁻¹' B)
    rw [← integral_indicator_one E _ (hf hB), ← integral_indicator_one E _ (hk hB)]
    apply integral_congr_of_null E hN hz (bounded_indicator _ (hf hB) (bounded_const 1))
      (bounded_indicator _ (hk hB) (bounded_const 1))
    intro s hs
    by_cases h : k s ∈ B <;> simp [Set.indicator, he s hs, h]

theorem pvmIntegral_congr : PVMSpec.pvmIntegral_congr.{u,v} := by
  rintro S H _ _ _ _ E f g hf hg ⟨N, hN, hz, he⟩
  apply congrArg limitOperator
  funext n
  apply integral_congr_of_null E hN hz (boundedMeasurable_truncation hf n)
    (boundedMeasurable_truncation hg n)
  intro s hs
  simp only [truncation, Set.indicator_apply, Set.mem_ofPred_eq, he s hs]

end FourVolumeAnalysis.AN09
