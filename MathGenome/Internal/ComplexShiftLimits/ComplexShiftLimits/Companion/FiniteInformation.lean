import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.FiniteInformation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPinsker
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped BigOperators ENNReal

namespace ComplexShiftLimits.Companion.FiniteInformation

open OrdinaryV89.ApEntropyDefsSpec
open FiniteInformationSpec

open private correctedTerm correctedTerm_nonneg relativeEntropy_eq_sum_correctedTerm
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence
open private sum_positive_difference
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPinsker
open private divergence_data
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformation

noncomputable abbrev klSum : KLSumType := @FiniteInformationSpec.klSum

theorem entropyFormula : EntropyFormula := by
  intro α _ p hp
  unfold entropyReal entropy
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [ENNReal.toReal_ofReal (Real.negMulLog_nonneg (hp.1 a)
      (OrdinaryV89.IsProbabilityVector.le_one hp a)), Real.negMulLog_eq_neg]

theorem entropySupportBound : EntropySupportBound := by
  intro α _ p hp
  have h := OrdinaryV89.ApEntropy.entropySupportBound hp (Set.toFinite (Function.support p))
  have hlog : 0 ≤ Real.log ((Function.support p).ncard : ℝ) := by
    apply Real.log_nonneg
    have hs : (Function.support p).Nonempty := by
      by_contra he
      have hp0 (a : α) : p a = 0 := by
        by_contra ha
        exact he ⟨a, ha⟩
      have hn := OrdinaryV89.IsProbabilityVector.tsum_eq_one hp
      simp [hp0] at hn
    exact_mod_cast hs.ncard_pos
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hlog)

private theorem klSum_eq_sum {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbabilityVector p) :
    klSum p q = ∑ a, relativeEntropyTerm (p a) (q a) := by
  classical
  rw [klSum, FiniteInformationSpec.klSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : 0 < p a
  · simp [h, relativeEntropyTerm]
  · have hzero := le_antisymm (le_of_not_gt h) (hp.1 a)
    simp [hzero, relativeEntropyTerm]

theorem coveredKL : CoveredKL := by
  intro α _ p q hp hq hc
  have hn (a : α) : 0 ≤ correctedTerm (p a) (q a) :=
    correctedTerm_nonneg (hp.1 a) (hq.1 a) (hc a)
  have hp1 : ∑ a, p a = 1 := by
    simpa only [tsum_fintype] using OrdinaryV89.IsProbabilityVector.tsum_eq_one hp
  have hq1 : ∑ a, q a = 1 := by
    simpa only [tsum_fintype] using OrdinaryV89.IsProbabilityVector.tsum_eq_one hq
  have heq : ∑ a, correctedTerm (p a) (q a) = klSum p q := by
    rw [klSum_eq_sum hp]
    simp only [correctedTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1,
      add_sub_cancel_right]
  have hk := heq ▸ Finset.sum_nonneg (fun a _ => hn a)
  have hd : relativeEntropy p q = ENNReal.ofReal (klSum p q) := by
    change OrdinaryV89.relativeEntropy p q = _
    rw [relativeEntropy_eq_sum_correctedTerm hp hq hc, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ => hn a), heq]
  exact ⟨hk, hd, hd ▸ ENNReal.toReal_ofReal hk⟩

theorem klParts : KLParts := by
  intro α _ p q hp hq hc
  dsimp only
  refine ⟨?_, ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top), ?_⟩
  · simpa only [tsum_fintype, relativeEntropyTerm] using
      OrdinaryV89.relativeEntropy_parts_le hp hq hc
  · classical
    simp only [relativeEntropy, ite_eq_left hc, tsum_fintype, relativeEntropyTerm]

theorem uncoveredKL : UncoveredKL := by
  intro α _ p q _ _ ⟨a, hp, hq⟩
  classical
  have hc : ¬ Covers p q := fun h => (h a hp).ne' hq
  simp [relativeEntropy, hc]

theorem groupingDecreasesKL : GroupingDecreasesKL := by
  intro α β _ _ f p q hp hq
  classical
  have hgroup (r : α → ℝ) (b : β) :
      OrdinaryV89.ApDivergenceSpec.mergeLetters f r b =
        ∑ a ∈ Finset.univ.filter (fun a => f a = b), r a := by
    change (∑' a : ↑({a | f a = b} : Set α), r a) = _
    rw [tsum_subtype ({a | f a = b} : Set α) r, tsum_fintype, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    simp [Set.indicator]
  have hb := OrdinaryV89.relativeEntropy_mergeLetters_le f hp hq
  have hfun (r : α → ℝ) : OrdinaryV89.mergeLetters f r =
      fun b => ∑ a ∈ Finset.univ.filter (fun a => f a = b), r a := funext (hgroup r)
  rw [hfun p, hfun q] at hb
  exact hb

theorem pinsker : Pinsker := by
  intro α _ p q hp hq
  classical
  dsimp only
  have hhalf : totalVariation p q = (∑ a, |p a - q a|) / 2 := by
    unfold totalVariation
    rw [tsum_fintype]
  have hgap : totalVariation p q =
      (∑ a ∈ Finset.univ.filter (fun a => q a < p a), p a) -
      (∑ a ∈ Finset.univ.filter (fun a => q a < p a), q a) := by
    change OrdinaryV89.totalVariation p q = _
    rw [← sum_positive_difference hp hq, tsum_fintype,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : q a < p a
    · simp [h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  have hsq : (∑ a, |p a - q a|) ^ 2 / 2 = 2 * totalVariation p q ^ 2 := by
    rw [hhalf]
    ring
  refine ⟨hhalf, hgap, ?_, ?_⟩
  · rw [hsq, hgap]
  · rw [hsq]
    exact OrdinaryV89.pinsker hp hq

theorem predictionDifference : PredictionDifference := by
  intro α _ p q hp hq f hf
  have h := OrdinaryV89.expectationDifference_sq_le_two_relativeEntropy hp hq f
    (fun a => (Real.norm_eq_abs (f a)).trans_le (hf a))
  simpa only [tsum_fintype, smul_eq_mul, Real.norm_eq_abs, sq_abs] using h

theorem conditionalEntropyFormula : ConditionalEntropyFormula := by
  intro Ω α m _ _ _ μ _ F C hF hC
  let _ : MeasurableSpace Ω := m
  refine (OrdinaryV89.conditionalEntropyReal_eq_integral μ hF C
    (OrdinaryV89.conditionalEntropy_ne_top_of_finite μ F C)).trans ?_
  exact integral_congr_ae
    ((OrdinaryV89.conditionalLaw_ae_isProbabilityVector μ hF hC).mono
      fun _ hp => entropyFormula hp)

theorem conditioningDecreases : ConditioningDecreases := by
  intro Ω α m _ _ _ μ _ F G C hFG hG hC
  let _ : MeasurableSpace Ω := m
  exact ENNReal.toReal_mono (OrdinaryV89.conditionalEntropy_ne_top_of_finite μ F C)
    (OrdinaryV89.ApEntropy.conditioningDecreases μ hFG hG hC)

theorem conditionalChainRule : ConditionalChainRule := by
  intro Ω α β m mα _ _ _ _ _ μ _ F C B hF hC hB
  let _ : MeasurableSpace Ω := m
  have h := congrArg ENNReal.toReal (OrdinaryV89.ApEntropy.conditionalChainRule μ hF hC hB)
  rw [ENNReal.toReal_add (OrdinaryV89.conditionalEntropy_ne_top_of_finite μ F C)
    (OrdinaryV89.conditionalEntropy_ne_top_of_finite μ (F ⊔ mα.comap C) B)] at h
  exact h

theorem conditionalSubadditivity : ConditionalSubadditivity := by
  intro Ω α β m _ _ _ _ _ _ μ _ F C B hF hC hB
  let _ : MeasurableSpace Ω := m
  rw [conditionalChainRule μ hF hC hB]
  apply add_le_add_right
  exact conditioningDecreases μ le_sup_left
    (sup_le hF (measurable_iff_comap_le.mp hC)) hB

theorem posteriorTower : PosteriorTower := by
  intro Ω α m _ _ _ μ _ F G C hFG hG hC _ a
  let _ : MeasurableSpace Ω := m
  exact OrdinaryV89.ApInformation.posteriorTower μ hFG hG hC a

theorem expectedDivergence : ExpectedDivergence := by
  intro Ω α m _ _ _ μ _ F G C hFG hG hC
  let _ : MeasurableSpace Ω := m
  let p := conditionalLaw μ G C
  let q := conditionalLaw μ F C
  have hF := hFG.trans hG
  have hp := OrdinaryV89.conditionalLaw_ae_isProbabilityVector μ hG hC
  have hq := OrdinaryV89.conditionalLaw_ae_isProbabilityVector μ hF hC
  have hz := OrdinaryV89.ApInformation.posteriorZero μ hFG hG hC
  have hcover : ∀ᵐ ω ∂μ, Covers (p ω) (q ω) := by
    filter_upwards [hq, hz] with ω hq hz
    exact fun a ha => lt_of_le_of_ne (hq.1 a) (Ne.symm (fun he => ha.ne' (hz a he)))
  have hreal : (fun ω => (relativeEntropy (p ω) (q ω)).toReal) =ᵐ[μ]
      (fun ω => klSum (p ω) (q ω)) := by
    filter_upwards [hp, hq, hcover] with ω hp hq hc
    exact (coveredKL hp hq hc).2.2
  obtain ⟨hi, _, he⟩ := divergence_data (μ := μ) hFG hG hC
  have hwhole := he Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ] at hwhole
  refine ⟨hcover, OrdinaryV89.ApInformation.expectedDivergence μ hFG hG hC,
    hi.congr hreal, ?_⟩
  calc
    (∫ ω, klSum (p ω) (q ω) ∂μ) =
        ∫ ω, (relativeEntropy (p ω) (q ω)).toReal ∂μ := (integral_congr_ae hreal).symm
    _ = (∫ ω, entropyReal (q ω) ∂μ) - (∫ ω, entropyReal (p ω) ∂μ) := hwhole
    _ = _ := congrArg₂ (· - ·)
      (OrdinaryV89.conditionalEntropyReal_eq_integral μ hF C
        (OrdinaryV89.conditionalEntropy_ne_top_of_finite μ F C)).symm
      (OrdinaryV89.conditionalEntropyReal_eq_integral μ hG C
        (OrdinaryV89.conditionalEntropy_ne_top_of_finite μ G C)).symm

end ComplexShiftLimits.Companion.FiniteInformation
