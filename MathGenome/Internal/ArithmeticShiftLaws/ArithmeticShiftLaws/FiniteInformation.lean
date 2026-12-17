import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FiniteInformation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.FiniteInformation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFacts

open MeasureTheory
open scoped BigOperators ENNReal

namespace ArithmeticShiftLaws.FiniteInformation

open FiniteInformationSpec
open OrdinaryV89.ApEntropyDefsSpec
open ShiftLimits.EntropySpec (entropyBits conditionalEntropyBits)

theorem entropyFormula : EntropyFormula :=
  ComplexShiftLimits.Companion.FiniteInformation.entropyFormula

theorem entropyBitsFormula : EntropyBitsFormula := by
  intro α _ p hp
  rw [entropyBits, entropyFormula hp, neg_div, Finset.sum_div]
  simp only [Real.logb, mul_div_assoc]

private theorem probabilityVectors_convex {α : Type*} [Fintype α] :
    Convex ℝ {p : α → ℝ | IsProbabilityVector p} := by
  intro p hp q hq a b ha hb hab
  change IsProbabilityVector p at hp
  change IsProbabilityVector q at hq
  have hp_sum : ∑ i, p i = 1 := by
    simpa only [tsum_fintype] using OrdinaryV89.IsProbabilityVector.tsum_eq_one hp
  have hq_sum : ∑ i, q i = 1 := by
    simpa only [tsum_fintype] using OrdinaryV89.IsProbabilityVector.tsum_eq_one hq
  have hnonneg (i : α) : 0 ≤ a * p i + b * q i :=
    add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  change IsProbabilityVector (a • p + b • q)
  refine ⟨hnonneg, ?_⟩
  change (∑' i, ENNReal.ofReal (a * p i + b * q i)) = 1
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, hq_sum]
  simp only [mul_one, hab, ENNReal.ofReal_one]

theorem entropyStrictConcavity : EntropyStrictConcavity := by
  classical
  intro α _
  let _ : Fintype α := Fintype.ofFinite α
  refine ⟨probabilityVectors_convex, ?_⟩
  intro p hp q hq hpq a b ha hb hab
  have hm := probabilityVectors_convex hp hq ha.le hb.le hab
  change IsProbabilityVector p at hp
  change IsProbabilityVector q at hq
  change IsProbabilityVector (a • p + b • q) at hm
  have hsum (r : α → ℝ) (hr : IsProbabilityVector r) :
      entropyReal r = ∑ i, Real.negMulLog (r i) := by
    rw [entropyFormula hr, ← Finset.sum_neg_distrib]
    simp only [Real.negMulLog_eq_neg]
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
    by_contra! h
    exact hpq (funext h)
  rw [hsum p hp, hsum q hq, hsum _ hm]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    exact Real.concaveOn_negMulLog.2 (hp.1 i) (hq.1 i) ha.le hb.le hab
  · exact ⟨j, Finset.mem_univ j,
      Real.strictConcaveOn_negMulLog.2 (hp.1 j) (hq.1 j) hj ha hb hab⟩

theorem entropyBitsStrictConcavity : EntropyBitsStrictConcavity := by
  intro α _
  have h : StrictConcaveOn ℝ {p : α → ℝ | IsProbabilityVector p} entropyReal :=
    entropyStrictConcavity
  refine ⟨h.1, ?_⟩
  intro p hp q hq hpq a b ha hb hab
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt := div_lt_div_of_pos_right (h.2 hp hq hpq ha hb hab) hlog
  simpa only [entropyBits, smul_eq_mul, add_div, mul_div_assoc] using hlt

theorem entropySupportBound : EntropySupportBound :=
  ComplexShiftLimits.Companion.FiniteInformation.entropySupportBound

theorem entropyBitsSupportBound : EntropyBitsSupportBound :=
  ShiftLimits.entropySupportBound

theorem coveredKL : CoveredKL :=
  ComplexShiftLimits.Companion.FiniteInformation.coveredKL

theorem uncoveredKL : UncoveredKL :=
  ComplexShiftLimits.Companion.FiniteInformation.uncoveredKL

theorem groupingDecreasesKL : GroupingDecreasesKL :=
  ComplexShiftLimits.Companion.FiniteInformation.groupingDecreasesKL

theorem pinsker : Pinsker :=
  ComplexShiftLimits.Companion.FiniteInformation.pinsker

theorem conditionalEntropyFormula : ConditionalEntropyFormula :=
  ComplexShiftLimits.Companion.FiniteInformation.conditionalEntropyFormula

theorem conditionalEntropyBitsFormula : ConditionalEntropyBitsFormula := by
  intro Ω α m _ _ _ μ _ F C hF hC
  let _ : MeasurableSpace Ω := m
  have hFint : conditionalEntropyReal (m := m) μ F C =
      ∫ ω, entropyReal (conditionalLaw (m := m) μ F C ω) ∂μ :=
    OrdinaryV89.conditionalEntropyReal_eq_integral μ hF C
      (OrdinaryV89.conditionalEntropy_ne_top_of_finite μ F C)
  simp only [conditionalEntropyBits, entropyBits, integral_div, hFint]

theorem conditionalChainRule : ConditionalChainRule :=
  ComplexShiftLimits.Companion.FiniteInformation.conditionalChainRule

theorem conditionalSubadditivity : ConditionalSubadditivity :=
  ComplexShiftLimits.Companion.FiniteInformation.conditionalSubadditivity

theorem conditioningDecreases : ConditioningDecreases :=
  ComplexShiftLimits.Companion.FiniteInformation.conditioningDecreases

theorem posteriorTower : PosteriorTower :=
  ComplexShiftLimits.Companion.FiniteInformation.posteriorTower

theorem expectedDivergence : ExpectedDivergence :=
  ComplexShiftLimits.Companion.FiniteInformation.expectedDivergence

theorem conditionalChainRuleBits : ConditionalChainRuleBits :=
  ComplexShiftLimits.EntropyFacts.chainRule

theorem conditionalSubadditivityBits : ConditionalSubadditivityBits :=
  ComplexShiftLimits.EntropyFacts.subadditivity

theorem conditioningDecreasesBits : ConditioningDecreasesBits :=
  ComplexShiftLimits.EntropyFacts.conditioningDecreases

theorem conditioningEqualityBits : ConditioningEqualityBits :=
  ComplexShiftLimits.EntropyFacts.conditioningEquality

theorem conditioningEquality : ConditioningEquality := by
  intro Ω α m _ _ _ μ _ F G C hFG hG hC
  let _ : MeasurableSpace Ω := m
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h := conditioningEqualityBits μ hFG hG hC
  simpa only [conditionalEntropyBits, div_left_inj' hlog] using h

end ArithmeticShiftLaws.FiniteInformation
