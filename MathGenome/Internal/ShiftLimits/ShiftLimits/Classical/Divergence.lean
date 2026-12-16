import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Divergence
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergenceChain
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPinsker
import Batteries.Tactic.OpenPrivate

open scoped ENNReal

namespace ShiftLimits.Classical.Divergence

open OrdinaryV89.ApEntropyDefsSpec (IsProbabilityVector Covers relativeEntropy totalVariation)
open OrdinaryV89.ApDivergenceSpec (mergeLetters)
open OrdinaryV89.ApPinskerSpec (chiSquareDivergence)

open private conditionalRow_isProbabilityVector from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergenceChain

private theorem tsum_eq_tsum_positive_support {α : Type*} (p : α → ℝ) (f : α → ℝ≥0∞)
    (hz : ∀ a, ¬ 0 < p a → f a = 0) :
    (∑' a, f a) = ∑' a : {a // 0 < p a}, f a := by
  classical
  let s : Set α := {a | 0 < p a}
  change (∑' a, f a) = ∑' a : s, f a
  rw [tsum_subtype]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ s
  · exact (Set.indicator_of_mem ha f).symm
  · rw [Set.indicator_of_notMem ha f]
    exact hz a ha

theorem relativeEntropy_on_support : DivergenceSpec.RelativeEntropyOnSupport := by
  intro α _ p q hp _ hc
  unfold relativeEntropy
  rw [ite_eq_left hc]
  unfold OrdinaryV89.ApEntropyDefsSpec.relativeEntropyTerm
  have hz (a : α) (ha : ¬ 0 < p a) : p a = 0 :=
    le_antisymm (le_of_not_gt ha) (hp.1 a)
  congr 1 <;> exact tsum_eq_tsum_positive_support p _ (fun a ha => by simp [hz a ha])

theorem relativeEntropy_of_uncovered : DivergenceSpec.RelativeEntropyOfUncovered := by
  intro α p q h
  obtain ⟨a, hp, hq⟩ := h
  have hc : ¬ Covers p q := fun h => (h a hp).ne' hq
  simp [relativeEntropy, hc]

theorem negativePart_bound : DivergenceSpec.NegativePartBound :=
  @OrdinaryV89.relativeEntropy_negativePart_le

theorem negativePart_sum_bound : DivergenceSpec.NegativePartSumBound :=
  @OrdinaryV89.relativeEntropy_negativePartSum_le

theorem relativeEntropy_parts_le : DivergenceSpec.RelativeEntropyPartsLe :=
  @OrdinaryV89.relativeEntropy_parts_le

theorem mergeLetters_isProbabilityVector : DivergenceSpec.MergeLettersIsProbabilityVector :=
  @OrdinaryV89.mergeLetters_isProbabilityVector

theorem applyKernel_isProbabilityVector : DivergenceSpec.ApplyKernelIsProbabilityVector :=
  @OrdinaryV89.applyKernel_isProbabilityVector

theorem relativeEntropy_mergeLetters_le : DivergenceSpec.RelativeEntropyMergeLettersLe :=
  @OrdinaryV89.relativeEntropy_mergeLetters_le

theorem relativeEntropy_applyKernel_le : DivergenceSpec.RelativeEntropyApplyKernelLe :=
  @OrdinaryV89.relativeEntropy_applyKernel_le

theorem conditionalRow_is_probability : DivergenceSpec.ConditionalRowIsProbabilityVector :=
  fun hp _ ha => conditionalRow_isProbabilityVector hp ha

theorem relativeEntropy_chainRule : DivergenceSpec.RelativeEntropyChainRule := by
  intro α β _ _ p q hp hq
  refine (OrdinaryV89.relativeEntropy_chainRule hp hq).trans ?_
  congr 1
  apply tsum_eq_tsum_positive_support
  intro a ha
  rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt ha), zero_mul]

theorem relativeEntropy_chainRule_of_uncovered_marginal :
    DivergenceSpec.RelativeEntropyChainRuleOfUncoveredMarginal := by
  intro α β _ _ p q hp hq hc
  have ht := (OrdinaryV89.relativeEntropy_chainRule_of_uncovered_marginal hp hq hc).1
  exact ⟨ht, (relativeEntropy_chainRule hp hq).symm.trans ht⟩

theorem totalVariation_formula : DivergenceSpec.TotalVariationFormula := fun _ _ => rfl

theorem totalVariation_attained : DivergenceSpec.TotalVariationAttained :=
  @OrdinaryV89.totalVariation_attained

theorem eventDiscrepancy_le : DivergenceSpec.EventDiscrepancyLe :=
  @OrdinaryV89.eventDiscrepancy_le_totalVariation

theorem totalVariation_maximal_eventDiscrepancy :
    DivergenceSpec.TotalVariationMaximalEventDiscrepancy := by
  intro α _ p q hp hq
  refine ⟨⟨{a | q a ≤ p a}, ?_⟩, ?_⟩
  · change |(∑' a : {a // q a ≤ p a}, p a) - (∑' a : {a // q a ≤ p a}, q a)| =
      totalVariation p q
    rw [← totalVariation_attained hp hq]
    exact abs_of_nonneg (div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num))
  · rintro _ ⟨s, rfl⟩
    exact eventDiscrepancy_le hp hq s

theorem expectationDifference_le : DivergenceSpec.ExpectationDifferenceLe :=
  @OrdinaryV89.expectationDifference_le_two_totalVariation

theorem pinsker : DivergenceSpec.Pinsker := @OrdinaryV89.pinsker

theorem chiSquare_on_support : DivergenceSpec.ChiSquareOnSupport := by
  intro α p q hq
  unfold chiSquareDivergence
  apply tsum_eq_tsum_positive_support
  intro a ha
  have hq0 := le_antisymm (le_of_not_gt ha) (hq a)
  simp [hq0]

theorem relativeEntropy_le_chiSquare : DivergenceSpec.RelativeEntropyLeChiSquare := by
  intro α _ p q hp hq hc
  exact (OrdinaryV89.relativeEntropy_le_chiSquare hp hq hc).trans_eq (chiSquare_on_support hq.1)

private theorem sign_variance {q : Bool → ℝ} (hq : IsProbabilityVector q) :
    q true * (1 - (q true - q false))^2 + q false * (-1 - (q true - q false))^2 =
      1 - (q true - q false)^2 := by
  have hs := OrdinaryV89.IsProbabilityVector.tsum_eq_one hq
  rw [tsum_fintype, Fintype.sum_bool] at hs
  have hf : q false = 1 - q true := by linarith
  rw [hf]
  ring

theorem chiSquare_signs : DivergenceSpec.ChiSquareSigns := by
  intro p q hp hq hc
  dsimp
  rw [sign_variance hq]
  exact OrdinaryV89.chiSquareDivergence_signs hp hq hc

theorem chiSquare_signs_degenerate : DivergenceSpec.ChiSquareSignsDegenerate := by
  intro p q hp hq hc hd
  have hs := OrdinaryV89.IsProbabilityVector.tsum_eq_one hq
  rw [tsum_fintype, Fintype.sum_bool] at hs
  have hvar : 1 - (q true - q false)^2 = 0 := by
    rcases hd with ht | hf
    · have hf : q false = 1 := by linarith
      norm_num [ht, hf]
    · have ht : q true = 1 := by linarith
      norm_num [ht, hf]
  exact (OrdinaryV89.chiSquareDivergence_signs hp hq hc).trans (by simp [hvar])

end ShiftLimits.Classical.Divergence
