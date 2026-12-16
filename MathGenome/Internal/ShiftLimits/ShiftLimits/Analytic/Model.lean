import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Model
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelDefs

namespace ShiftLimits.Analytic.Model

noncomputable section

open ShiftLimits.Analytic.ModelSpec

abbrev modelLog : scaleType := LocalUniformity.modelLog
abbrev modelLogLog : scaleType := LocalUniformity.modelLogLog
abbrev modelCutoff : scaleType := LocalUniformity.modelCutoff
abbrev modelHeight : scaleType := LocalUniformity.modelHeight
abbrev modelLower : scaleType := LocalUniformity.modelLower
abbrev modelUpper : scaleType := LocalUniformity.modelUpper
abbrev modelUpperLog : scaleType := LocalUniformity.modelUpperLog
abbrev modelDivisorCutoff : scaleType := LocalUniformity.modelDivisorCutoff
abbrev roughDensity : scaleType := LocalUniformity.roughDensity
abbrev roughNumbers : numberSetType := LocalUniformity.roughNumbers
abbrev smoothNumbers : numberSetType := LocalUniformity.smoothNumbers
abbrev completeExtension : sequenceType := LocalUniformity.completeExtension
abbrev roughCoefficients : roughCoefficientsType := @LocalUniformity.roughCoefficients
abbrev roughDirichletSeries : seriesType := @LocalUniformity.roughDirichletSeries
abbrev LargeScale : scaleDomainType := LocalUniformity.ModelSpec.LargeScale
abbrev zeroPair : pairType := LocalUniformity.ModelSpec.zeroPair
abbrev objective : objectiveType := LocalUniformity.ModelSpec.objective
abbrev AdmissiblePair : admissibilityType := LocalUniformity.ModelSpec.AdmissiblePair
abbrev IsMaximizer : choiceType := LocalUniformity.ModelSpec.IsMaximizer
abbrev IsChoice : choiceType := LocalUniformity.ModelSpec.IsChoice
abbrev coefficient : coefficientType := LocalUniformity.ModelSpec.coefficient
abbrev model : modelType := LocalUniformity.ModelSpec.model
abbrev complete : modelType := LocalUniformity.ModelSpec.complete

theorem cutoff_eventually_gt : cutoffEventuallyGtStatement :=
  OrdinaryV89.ModelDefs.cutoff_eventually_gt

theorem one_rough : oneRoughStatement :=
  OrdinaryV89.ModelDefs.one_rough

theorem one_smooth : oneSmoothStatement :=
  OrdinaryV89.ModelDefs.one_smooth

theorem rough_dirichlet_series : roughSeriesStatement := by
  intro R b q _ ψ z hb hz
  have hzero : LocalUniformity.roughCoefficients R b ψ 0 = 0 := by
    simp [LocalUniformity.roughCoefficients, LocalUniformity.roughNumbers]
  have hs := OrdinaryV89.ModelDefs.rough_dirichlet_series R b ψ z hb hz
  have habs := LocalUniformity.ModelData.rough_summable R b ψ z hb hz
  refine ⟨hs, ?_⟩
  change Summable (LSeries.term (LocalUniformity.roughCoefficients R b ψ) z) at habs
  simpa only [LSeries.term_def₀ hzero] using summable_norm_iff.mpr habs

theorem complete_extension : completeExtensionStatement :=
  OrdinaryV89.ModelDefs.complete_extension

theorem maximizer_exists : maximizerExistsStatement :=
  OrdinaryV89.ModelDefs.maximizer_exists

theorem choice_rule : choiceRuleStatement :=
  OrdinaryV89.ModelDefs.choice_rule

theorem is_choice_iff_maximizer : isChoiceIffMaximizerStatement :=
  OrdinaryV89.ModelDefs.is_choice_iff_maximizer

theorem coefficient_central : coefficientCentralStatement :=
  OrdinaryV89.ModelDefs.coefficient_central

theorem coefficient_outer : coefficientOuterStatement :=
  OrdinaryV89.ModelDefs.coefficient_outer

theorem model_multiplicative : modelMultiplicativeStatement :=
  OrdinaryV89.ModelDefs.model_multiplicative

theorem model_one_bounded : modelOneBoundedStatement :=
  OrdinaryV89.ModelDefs.model_one_bounded

theorem model_prime_pow : modelPrimePowStatement :=
  OrdinaryV89.ModelDefs.model_prime_pow

theorem complete_model_prime_pow : completeModelPrimePowStatement :=
  OrdinaryV89.ModelDefs.complete_model_prime_pow

theorem small_prime_agreement : smallPrimeAgreementStatement :=
  OrdinaryV89.ModelDefs.small_prime_agreement

theorem zero_model : zeroModelStatement :=
  OrdinaryV89.ModelDefs.zero_model

theorem centered_maximizer : centeredMaximizerStatement :=
  OrdinaryV89.ModelDefs.centered_maximizer

end
end ShiftLimits.Analytic.Model
