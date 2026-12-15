import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingModel

open MeasureTheory

namespace OrdinaryV89.CodingSeed

open CodingSeedSpec

noncomputable section

abbrev completedPrefix : completedPrefixType := @CodingSeedSpec.completedPrefix
abbrev decoderInformation : decoderInformationType :=
  @CodingSeedSpec.decoderInformation
abbrev messageEntropy : messageEntropyType := @CodingSeedSpec.messageEntropy
abbrev weightedError : weightedErrorType := @CodingSeedSpec.weightedError
abbrev Seed : seedType := @CodingSeedSpec.Seed
abbrev Seed.rho : rhoType := @CodingSeedSpec.Seed.rho
abbrev Seed.K₀ : entropyType := @CodingSeedSpec.Seed.K₀
abbrev HasSeeds : hasSeedsType := @CodingSeedSpec.HasSeeds

theorem completedPrefix_apply : completedPrefixApplyStatement := by
  intro Ω mΩ P t s hs
  have hId : @Measurable Ω Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M t))))
      P.completedSpace id := by
    intro A hA
    exact NullMeasurableSet.mono_ac hA (CodingModel.prefix_absolutelyContinuous P t)
  exact Measure.map_apply hId hs

theorem completedPrefix_probability : completedPrefixProbabilityStatement := by
  intro Ω mΩ P t
  exact ⟨(completedPrefix_apply P t MeasurableSet.univ).trans (P.probability t).measure_univ⟩

theorem decoderInformation_le_completed : decoderInformationLeCompletedStatement := by
  intro Ω mΩ P F k C hC
  have hMeasurable : @Measurable Ω (Fin k) P.completedSpace _ C := by
    intro A hA
    obtain ⟨s, hs, heq⟩ := hC hA
    exact NullMeasurableSet.congr hs heq.symm
  exact sup_le (CodingModel.information_le_completed P F) hMeasurable.comap_le

end
end OrdinaryV89.CodingSeed
