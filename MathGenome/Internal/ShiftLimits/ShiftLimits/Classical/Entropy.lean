import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Entropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCountableEntropy

open MeasureTheory
open scoped ENNReal BigOperators

namespace ShiftLimits.Classical.Entropy

open OrdinaryV89

theorem finiteEntropyFormula : EntropySpec.FiniteEntropyFormula := by
  intro α _ p hp
  change (∑' a, ENNReal.ofReal (Real.negMulLog (p a))).toReal = _
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [ENNReal.toReal_ofReal (Real.negMulLog_nonneg (hp.1 a) (IsProbabilityVector.le_one hp a)),
      Real.negMulLog_eq_neg]

theorem continuousOnSimplex : EntropySpec.ContinuousOnSimplex := by
  intro α _
  have h : Continuous (fun p : α → ℝ => ∑ a, Real.negMulLog (p a)) :=
    continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp (continuous_apply a)
  refine h.continuousOn.congr fun p hp => ?_
  simpa only [Real.negMulLog_eq_neg, Finset.sum_neg_distrib] using
    (finiteEntropyFormula (p := p) hp)

theorem finiteConditionalEntropyFormula : EntropySpec.FiniteConditionalEntropyFormula := by
  intro α Ω _ m μ _ G A hG
  have hfin := OrdinaryV89.conditionalEntropy_ne_top_of_finite (m := m) μ G A
  exact ⟨hfin, OrdinaryV89.conditionalEntropyReal_eq_integral (m := m) μ hG A hfin⟩

theorem entropySupportBound : EntropySpec.EntropySupportBound :=
  ApEntropy.entropySupportBound

theorem letterRangeBound : EntropySpec.LetterRangeBound :=
  ApEntropy.letterRangeBound

theorem conditionalSupportBound : EntropySpec.ConditionalSupportBound :=
  ApEntropy.conditionalSupportBound

theorem conditioningDecreases : EntropySpec.ConditioningDecreases :=
  ApCountableEntropy.conditioningDecreases

theorem conditionalChainRule : EntropySpec.ConditionalChainRule :=
  ApCountableEntropy.conditionalChainRule

theorem conditionalSubadditivity : EntropySpec.ConditionalSubadditivity :=
  ApCountableEntropy.conditionalSubadditivity

theorem entropyOfDeterminedLetter : EntropySpec.EntropyOfDeterminedLetter :=
  ApCountableEntropy.entropyOfDeterminedLetter

private theorem conditionalEntropy_congr_ae {α Ω : Type*} [Countable α]
    [m : MeasurableSpace Ω] {μ : Measure Ω} (G : MeasurableSpace Ω)
    {A B : Ω → α} (hAB : A =ᵐ[μ] B) :
    @conditionalEntropy _ _ m μ G A = @conditionalEntropy _ _ m μ G B := by
  classical
  have hlaw (a : α) :
      (fun ω => @conditionalLaw _ _ m μ G A ω a) =ᵐ[μ]
        (fun ω => @conditionalLaw _ _ m μ G B ω a) := by
    have hatom : (A ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) =ᵐ[μ]
        (B ⁻¹' {a}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      filter_upwards [hAB] with ω hω
      simp [Set.indicator_apply, hω]
    filter_upwards [condLExp_congr_ae (mΩ := G) hatom] with ω hω
    exact congrArg ENNReal.toReal hω
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hlaw] with ω hω
  exact congrArg entropy (funext hω)

theorem entropyOfAeDeterminedLetter : EntropySpec.EntropyOfAeDeterminedLetter := by
  intro α β Ω _ _ m mα _ _ _ μ _ G A B R hG hA hR hRB
  obtain ⟨hzero, hle⟩ := entropyOfDeterminedLetter (m := m) μ hG hA hR
  exact ⟨(conditionalEntropy_congr_ae (m := m) (G ⊔ mα.comap A) hRB).symm.trans hzero,
    (conditionalEntropy_congr_ae (m := m) G hRB).symm.le.trans hle⟩

theorem entropyZeroIff : EntropySpec.EntropyZeroIff :=
  ApCountableEntropy.entropyZeroIff

private theorem probabilityVector_unique_mass_one {α : Type*} {p : α → ℝ}
    (hp : IsProbabilityVector p) {a b : α} (ha : p a = 1) (hb : p b = 1) : a = b := by
  classical
  by_contra hab
  have h := ENNReal.sum_le_tsum ({a, b} : Finset α) (f := fun c => ENNReal.ofReal (p c))
  rw [hp.2, Finset.sum_insert (by simpa using hab), Finset.sum_singleton,
    ha, hb, ENNReal.ofReal_one] at h
  norm_num at h

theorem zeroConditionalEntropyRecovery : EntropySpec.ZeroConditionalEntropyRecovery := by
  intro α Ω _ m _ _ μ _ G A hG hA hzero
  obtain ⟨R, hR, hRA, hmass⟩ := ApCountableEntropy.zeroConditionalEntropyRecovery (m := m) μ hG hA hzero
  refine ⟨R, hR, hRA, ?_⟩
  filter_upwards [hmass, OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA] with ω hω hp
  refine ⟨hω, fun b => ?_, fun e b hb => ?_⟩
  · rw [hω]
    exact IsProbabilityVector.le_one hp b
  · rw [hω] at hb
    rw [probabilityVector_unique_mass_one hp hω hb]

theorem zeroConditionalEntropyIffRecoverable : EntropySpec.ZeroConditionalEntropyIffRecoverable :=
  ApCountableEntropy.zeroConditionalEntropyIffRecoverable

end ShiftLimits.Classical.Entropy
