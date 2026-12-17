import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BSeedExamples
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DivisorWeightLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.SublinearSeed

open MeasureTheory OrdinaryV89

namespace ArithmeticShiftLaws.BSeedExamples

open BSeedExamplesSpecs
open ComplexShiftLimits.Companion
open CodingZeroEntropy.Specs (unitCutoff)

universe u

theorem singleDivisor : singleDivisorStatement := DivisorWeightLaws.single_divisor

theorem weightMoments : weightMomentsStatement := by
  intro P π w
  exact (DivisorWeightLaws.weight_properties π w).2.2

theorem weightDilation : weightDilationStatement := DivisorWeightLaws.dilation

theorem prefixConditioning : prefixConditioningStatement.{u} :=
  DivisorWeightLaws.prefix_conditioning

theorem blockSampling : blockSamplingStatement.{u} := by
  intro Ω _ A N D O r
  rw [BCodingData.blockErrorAsMean D O r]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let f (x : Ω) := |CodingObservableSpec.word O (N : ℕ) x i - D.B x i| ^ r
  let : IsProbabilityMeasure (A.M D.T) := A.probability D.T
  have hV : AEMeasurable (fun x => CodingObservableSpec.word O (N : ℕ) x i) (A.M D.T) :=
    ((measurable_pi_apply i).comp_aemeasurable
      (CodingObservable.word_properties O (N : ℕ)).1.aemeasurable).mono_ac
        (CodingModel.prefix_absolutelyContinuous A.toPrefixData D.T)
  have hB : AEMeasurable (fun x => D.B x i) (A.M D.T) :=
    (measurable_pi_apply i).comp_aemeasurable (CodingCode.word_nullMeasurable D).aemeasurable
  have hf : Integrable f (A.M D.T) := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp_aemeasurable (hV.sub hB)).pow_const r).aestronglyMeasurable
      (2 ^ r) (ae_of_all _ fun x => ?_)
    have hdiff : |CodingObservableSpec.word O (N : ℕ) x i - D.B x i| ≤ 2 :=
      (abs_sub _ _).trans (by
        linarith [(CodingObservable.word_properties O (N : ℕ)).2.2 x i, D.bounded_B x i])
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff r
  simpa only [Int.cast_natCast, f, CodingModelSpec.PrefixData.expectation,
    BCodingDataSpecs.blockWeightValue, CodingCodeSpec.blockWeight, BPrefixModelSpecs.wordValue,
    PrefixModelSpec.wordValue] using
    prefixConditioning A D.T D.law D.w₀ (i.val : ℤ) f hf

theorem fullWordSeeds : fullWordSeedsStatement.{u} := SublinearSeed.fullWordSeeds

theorem hasSeedsOfSublinearEntropy : hasSeedsOfSublinearEntropyStatement.{u} :=
  SublinearSeed.hasSeeds_of_sublinearEntropy

theorem normalizeSeedPrefix : normalizeSeedPrefixStatement.{u} := by
  intro Ω mΩ A O η s
  obtain ⟨Q, hQ, hM⟩ := InitialCodeData.normalizeSeedPrefix s
  have hunit : CodingRawSpec.integerCutoff 0 = unitCutoff := by
    apply Subtype.ext
    norm_num [CodingRawSpec.integerCutoff, unitCutoff]
  rw [hunit] at hM
  obtain ⟨O', hV, hχ, _, hw⟩ := hQ.observable O
  refine ⟨Q, hQ, hM, O', hV, hχ, ?_, ?_, ?_, ?_⟩
  · unfold CodingModelSpec.PrefixData.Readable
    rw [hQ.completed]
    intro E hE
    obtain ⟨t, ht, he⟩ := s.message_readable hE
    refine ⟨t, ht, ?_⟩
    rwa [hQ.ae_reference]
  · unfold BCodingDataSpecs.decoderInformationValue CodingSeedSpec.decoderInformation
      CodingModelSpec.PrefixData.Readable
    rw [hQ.low_prime]
    intro E hE
    obtain ⟨t, ht, he⟩ := s.decoder_readable hE
    refine ⟨t, ht, ?_⟩
    rwa [hQ.ae_reference]
  · unfold BCodingDataSpecs.seedErrorValue CodingSeedSpec.weightedError
    simp only [CodingModelSpec.PrefixData.expectation, hM, hQ.residue, hw]
  · unfold BCodingDataSpecs.seedMessageEntropyValue BCodingDataSpecs.seedEntropyValue
      CodingSeedSpec.Seed.K₀
    have hprior := hQ.low_prime s.F₀
    have hcompleted := hQ.completed
    let message := s.message
    let complete (μ : @Measure Ω mΩ) := @Measure.completion Ω mΩ μ
    let entropy (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (G : MeasurableSpace Ω) :=
      @ApEntropyDefsSpec.conditionalEntropyReal _ Ω m
        (@Measure.map Ω Ω (@NullMeasurableSpace.instMeasurableSpace Ω mΩ μ)
          m id (complete μ)) G message
    change entropy Q.toPrefixData.completedSpace (Q.M unitCutoff) (Q.lowPrimeInformation s.F₀) =
      entropy A.toPrefixData.completedSpace (A.M s.T₀) (A.lowPrimeInformation s.F₀)
    rw [hcompleted, hM, hprior]

end ArithmeticShiftLaws.BSeedExamples
