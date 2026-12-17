import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EntropyFacts
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPinsker
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal Topology
open OrdinaryV89

namespace ComplexShiftLimits.EntropyFacts

open private conditionalEntropy_tendsto from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private atom law_eq_condExp entropy_of_measurable from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy

private theorem logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem chainRule : Specs.ChainRule := ShiftLimits.conditionalEntropyChainRule

theorem subadditivity : Specs.Subadditivity := ShiftLimits.conditionalEntropySubadditive

theorem letterRangeBound : Specs.LetterRangeBound := ShiftLimits.letterEntropyRangeBound

theorem conditionalSupportBound : Specs.ConditionalSupportBound :=
  ShiftLimits.conditionalEntropySupportBound

theorem conditioningDecreases : Specs.ConditioningDecreases :=
  ShiftLimits.conditionalEntropyDecreases

theorem conditionalRangeBound : Specs.ConditionalRangeBound := by
  intro Ω α m _ _ _ μ _ G A hG hA
  let _ : MeasurableSpace Ω := m
  refine ⟨div_nonneg ENNReal.toReal_nonneg logTwoPos.le, ?_⟩
  calc
    _ ≤ ShiftLimits.EntropySpec.conditionalEntropyBits μ ⊥ A :=
      conditioningDecreases μ bot_le hG hA
    _ = ShiftLimits.EntropySpec.letterEntropyBits μ A := ShiftLimits.conditionalEntropyBot μ hA
    _ ≤ _ := by simpa only [Real.logb] using (letterRangeBound μ hA).2

theorem conditioningEquality : Specs.ConditioningEquality := by
  intro Ω α m _ _ _ μ _ F G A hFG hG hA
  let _ : MeasurableSpace Ω := m
  let _ : Fintype α := Fintype.ofFinite α
  let p := conditionalLaw (m := m) μ G A
  let q := conditionalLaw (m := m) μ F A
  have hF := hFG.trans hG
  change conditionalEntropyReal (m := m) μ G A / Real.log 2 =
    conditionalEntropyReal (m := m) μ F A / Real.log 2 ↔ p =ᵐ[μ] q
  constructor
  · intro he
    have hn : conditionalEntropyReal (m := m) μ G A = conditionalEntropyReal (m := m) μ F A := by
      simpa [div_eq_mul_inv, logTwoPos.ne'] using
        congrArg (fun x : ℝ => x * Real.log 2) he
    have hD : (∫⁻ x, relativeEntropy (p x) (q x) ∂μ) = 0 := by
      have h := ApInformation.expectedDivergence (m := m) μ hFG hG hA
      change (∫⁻ x, relativeEntropy (p x) (q x) ∂μ) =
        ENNReal.ofReal (conditionalEntropyReal (m := m) μ F A - conditionalEntropyReal (m := m) μ G A) at h
      rw [h, hn, sub_self, ENNReal.ofReal_zero]
    have hcoord (K : MeasurableSpace Ω) (hK : K ≤ m) (a : α) :
        Measurable[m] (fun x => conditionalLaw (m := m) μ K A x a) :=
      (conditionalLaw_measurable (m := m) μ K A a).mono hK le_rfl
    have hTV : Measurable[m] (fun x => totalVariation (p x) (q x)) := by
      simp only [totalVariation, ApEntropyDefsSpec.totalVariation, tsum_fintype]
      exact (Finset.measurable_sum _ fun a _ =>
        continuous_abs.measurable.comp ((hcoord G hG a).sub (hcoord F hF a))).div_const _
    let d : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (2 * totalVariation (p x) (q x) ^ 2)
    have hd : Measurable[m] d := (measurable_const.mul (hTV.pow_const 2)).ennreal_ofReal
    have hzero : (∫⁻ x, d x ∂μ) = 0 := by
      apply le_antisymm _ bot_le
      change (∫⁻ x, d x ∂μ) ≤ 0
      rw [← hD]
      apply lintegral_mono_ae
      filter_upwards [conditionalLaw_ae_isProbabilityVector (m := m) μ hG hA,
        conditionalLaw_ae_isProbabilityVector (m := m) μ hF hA] with x hp hq
      exact pinsker hp hq
    filter_upwards [(lintegral_eq_zero_iff hd).mp hzero] with x hx
    change ENNReal.ofReal (2 * totalVariation (p x) (q x) ^ 2) = 0 at hx
    have ht : totalVariation (p x) (q x) = 0 := by
      have hh := ENNReal.ofReal_eq_zero.mp hx
      nlinarith
    have hs : ∑ a, |p x a - q x a| = 0 := by
      simpa [totalVariation, ApEntropyDefsSpec.totalVariation, tsum_fintype] using ht
    funext a
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b (_ : b ∈ Finset.univ) => abs_nonneg (p x b - q x b))).mp hs a (Finset.mem_univ a)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · intro he
    have h : conditionalEntropy (m := m) μ G A = conditionalEntropy (m := m) μ F A :=
      lintegral_congr_ae (he.mono fun x hx => congrArg entropy hx)
    exact congrArg (fun x : ℝ≥0∞ => x.toReal / Real.log 2) h

theorem zeroIffRecoverable : Specs.ZeroIffRecoverable := by
  intro Ω α m _ _ _ μ _ G A hG hA
  classical
  let _ : MeasurableSpace Ω := m
  let _ : Fintype α := Fintype.ofFinite α
  change (conditionalEntropy (m := m) μ G A).toReal / Real.log 2 = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left logTwoPos.ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left (conditionalEntropy_ne_top_of_finite μ G A)]
  constructor
  · intro h
    obtain ⟨R, hR, he, _⟩ := ApEntropy.zeroConditionalEntropyRecovery (m := m) μ hG hA h
    exact ⟨R, hR, he⟩
  · rintro ⟨R, hR, he⟩
    have hv (a : α) : atom A a =ᵐ[μ] atom R a := by
      filter_upwards [he] with x hx
      change R x = A x at hx
      simp [atom, Set.indicator_apply, hx]
    have hq (a : α) : (fun x => conditionalLaw (m := m) μ G A x a) =ᵐ[μ]
        fun x => conditionalLaw (m := m) μ G R x a :=
      (law_eq_condExp (m := m) hA a).trans
        ((condExp_congr_ae (m := G) (hv a)).trans
          (law_eq_condExp (m := m) (hR.mono hG le_rfl) a).symm)
    have heq : conditionalEntropy (m := m) μ G A = conditionalEntropy (m := m) μ G R := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr hq] with x hx
      exact congrArg entropy (funext hx)
    rw [heq, entropy_of_measurable (m := m) (μ := μ) hG hR]

theorem increasingLimit : Specs.IncreasingLimit := by
  intro Ω α m _ _ _ μ _ A hA F hF hmono
  exact conditionalEntropy_tendsto (m := m) (μ := μ) hA F hF hmono

theorem blockRateLimit : Specs.BlockRateLimit := ShiftLimits.entropyRateTendsto

theorem rateEqPast : Specs.RateEqPast := ShiftLimits.entropyRateEqPast

end ComplexShiftLimits.EntropyFacts
