import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model

namespace OrdinaryV89.ModelDefs

noncomputable section

open ModelDefsSpec

abbrev ModelCharacter := LocalUniformity.ModelCharacter
abbrev ModelPair := LocalUniformity.ModelPair

abbrev modelLog := LocalUniformity.modelLog
abbrev modelLogLog := LocalUniformity.modelLogLog
abbrev modelCutoff := LocalUniformity.modelCutoff
abbrev modelHeight := LocalUniformity.modelHeight
abbrev modelLower := LocalUniformity.modelLower
abbrev modelUpper := LocalUniformity.modelUpper
abbrev modelUpperLog := LocalUniformity.modelUpperLog
abbrev modelDivisorCutoff := LocalUniformity.modelDivisorCutoff
abbrev roughDensity := LocalUniformity.roughDensity

abbrev smoothNumbers := LocalUniformity.smoothNumbers
abbrev roughNumbers := LocalUniformity.roughNumbers
abbrev roughDistanceSq : roughDistanceSqType := @LocalUniformity.roughDistanceSq
abbrev roughCoefficients : roughCoefficientsType := @LocalUniformity.roughCoefficients
abbrev roughDirichletSeries : roughDirichletSeriesType := @LocalUniformity.roughDirichletSeries
abbrev completeExtension := LocalUniformity.completeExtension
abbrev modelSequence : modelSequenceType := @LocalUniformity.modelSequence
abbrev completeModel : modelSequenceType := @LocalUniformity.completeModel

abbrev LargeScale := LocalUniformity.ModelSpec.LargeScale
abbrev zeroPair := LocalUniformity.ModelSpec.zeroPair
abbrev objective := LocalUniformity.ModelSpec.objective
abbrev AdmissiblePair := LocalUniformity.ModelSpec.AdmissiblePair
abbrev IsMaximizer := LocalUniformity.ModelSpec.IsMaximizer
abbrev IsChoice := LocalUniformity.ModelSpec.IsChoice
abbrev coefficient := LocalUniformity.ModelSpec.coefficient
abbrev model := LocalUniformity.ModelSpec.model
abbrev complete := LocalUniformity.ModelSpec.complete
abbrev remainder := LocalUniformity.ModelSpec.remainder

theorem cutoff_eventually_gt : cutoffEventuallyGtStatement :=
  LocalUniformity.ModelData.cutoff_eventually_gt

theorem one_smooth : oneSmoothStatement :=
  LocalUniformity.ModelData.one_smooth

theorem one_rough : oneRoughStatement :=
  LocalUniformity.ModelData.one_rough

theorem rough_dirichlet_series : roughDirichletSeriesStatement := by
  intro R b q _ ψ z hb hz
  have hzero : roughCoefficients R b ψ 0 = 0 := by
    simp [LocalUniformity.roughCoefficients, LocalUniformity.roughNumbers]
  have hs := (LocalUniformity.ModelData.rough_summable R b ψ z hb hz).LSeriesHasSum
  change HasSum (LSeries.term (LocalUniformity.roughCoefficients R b ψ) z)
    (LocalUniformity.roughDirichletSeries R b ψ z) at hs
  convert hs using 1
  exact funext fun n => (LSeries.term_def₀ hzero z n).symm

theorem complete_extension : completeExtensionStatement := by
  intro f
  exact ⟨⟨LocalUniformity.ModelData.completeExtension_one f,
    LocalUniformity.ModelData.completeExtension_multiplicative f⟩,
    LocalUniformity.ModelData.completeExtension_prime f,
    LocalUniformity.ModelData.completeExtension_one_bounded f⟩

private theorem normalized_nonzero {f : ArithmeticSequence} (hf : Multiplicative f) :
    ¬ ZeroOnPositive f := by
  intro hz
  have h : (1 : ℂ) = 0 := hf.1.symm.trans (hz 1 Nat.one_pos)
  exact one_ne_zero h

theorem maximizer_exists : maximizerExistsStatement := by
  intro f X hb hf hX
  exact LocalUniformity.Model.maximizer_exists f X hb hf.2 hX (normalized_nonzero hf)

theorem choice_exists : choiceExistsStatement := by
  intro f X hb hf hX
  exact LocalUniformity.Model.choice_exists f X hb ((multiplicative_dichotomy f).mpr hf) hX

theorem choice_rule : choiceRuleStatement := by
  obtain ⟨select, hselect⟩ := LocalUniformity.Model.choice_rule
  exact ⟨select, fun f X hb hf hX =>
    hselect f X hb ((multiplicative_dichotomy f).mpr hf) hX⟩

theorem is_choice_iff_maximizer : isChoiceIffMaximizerStatement := by
  intro f X a hf
  have h := normalized_nonzero hf
  exact ⟨fun ha => ha.2 h, fun ha => ⟨fun hz => (h hz).elim, fun _ => ha⟩⟩

theorem coefficient_central : coefficientCentralStatement := by
  intro f X a hf ha
  have h : ¬ LocalUniformity.ModelSpec.ZeroOnPositive f := normalized_nonzero hf
  simp [LocalUniformity.ModelSpec.coefficient, h, ha, prefixIndices, LocalUniformity.conjugate]

theorem coefficient_outer : coefficientOuterStatement := by
  intro f X a ha
  simp [LocalUniformity.ModelSpec.coefficient, not_le.mpr ha]

theorem model_multiplicative : modelMultiplicativeStatement := by
  intro f X a
  classical
  by_cases hz : LocalUniformity.ModelSpec.ZeroOnPositive f
  · simp [LocalUniformity.ModelSpec.model, LocalUniformity.ModelSpec.complete, hz,
      Multiplicative, CompletelyMultiplicative, LocalUniformity.CoprimeMultiplicative,
      LocalUniformity.CompletelyMultiplicative]
  · simp only [LocalUniformity.ModelSpec.model, LocalUniformity.ModelSpec.complete, ite_eq_right hz]
    exact ⟨⟨LocalUniformity.ModelData.model_one _ _ _ _,
      LocalUniformity.ModelData.model_multiplicative _ _ _ _⟩,
      ⟨LocalUniformity.ModelData.completeModel_one _ _ _ _,
        LocalUniformity.ModelData.completeModel_multiplicative _ _ _ _⟩⟩

theorem model_one_bounded : modelOneBoundedStatement := by
  intro f X a hf
  classical
  by_cases hz : LocalUniformity.ModelSpec.ZeroOnPositive f
  · simp [LocalUniformity.ModelSpec.model, LocalUniformity.ModelSpec.complete, hz,
      LocalUniformity.OneBounded]
  · simp only [LocalUniformity.ModelSpec.model, LocalUniformity.ModelSpec.complete, ite_eq_right hz]
    exact ⟨LocalUniformity.ModelData.model_one_bounded _ _ _ _ hf,
      LocalUniformity.ModelData.completeModel_one_bounded _ _ _ _ hf⟩

theorem model_prime_pow : modelPrimePowStatement := by
  intro f X a p k hf hp hk
  have hz : ¬ LocalUniformity.ModelSpec.ZeroOnPositive f := normalized_nonzero hf
  simpa only [LocalUniformity.ModelSpec.model, ite_eq_right hz] using
    LocalUniformity.ModelData.model_prime_pow (modelCutoff X) f a.xi.character a.tau p k hp hk

theorem complete_model_prime_pow : completeModelPrimePowStatement := by
  intro f X a p k hp
  classical
  by_cases hz : LocalUniformity.ModelSpec.ZeroOnPositive f
  · simp [LocalUniformity.ModelSpec.model, LocalUniformity.ModelSpec.complete, hz]
  · simpa only [LocalUniformity.ModelSpec.model, LocalUniformity.ModelSpec.complete, ite_eq_right hz]
      using LocalUniformity.ModelData.completeModel_prime_pow (modelCutoff X) f
        a.xi.character a.tau p k hp

theorem small_prime_agreement : smallPrimeAgreementStatement := by
  intro f X a p hf hp hR
  have hz : ¬ LocalUniformity.ModelSpec.ZeroOnPositive f := normalized_nonzero hf
  simpa only [LocalUniformity.ModelSpec.model, LocalUniformity.ModelSpec.complete, ite_eq_right hz] using
    LocalUniformity.ModelData.small_prime_agreement (modelCutoff X) f
      a.xi.character a.tau p hp hR

theorem zero_model : zeroModelStatement :=
  LocalUniformity.Model.zero_model

theorem centered_maximizer : centeredMaximizerStatement := by
  intro f X a ha ht hL u hu
  have hu' : |u| ≤ modelHeight X := calc
    |u| = |(u - a.tau) + a.tau| := by rw [sub_add_cancel]
    _ ≤ |u - a.tau| + |a.tau| := abs_add_le _ _
    _ ≤ modelHeight X / 2 + modelHeight X / 2 := add_le_add (hu.trans hL) ht
    _ = modelHeight X := by ring
  exact ha.2 ⟨a.xi, u⟩ ⟨ha.1.1, hu'⟩

end
end OrdinaryV89.ModelDefs
