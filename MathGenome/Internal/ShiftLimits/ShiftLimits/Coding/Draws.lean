import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Draws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScores

open Filter MeasureTheory OrdinaryV89
open scoped BigOperators ENNReal Topology

namespace ShiftLimits.Coding.Draws

open CodingDrawsSpec

noncomputable section

theorem dyadicPrimesHalfOpen : DrawsSpec.dyadicPrimesHalfOpenStatement :=
  PrimeCounts.dyadicPrimesHalfOpen

theorem weightedMertens : DrawsSpec.weightedMertensStatement :=
  PrimeCounts.weightedMertens

theorem reciprocalPrimeInterval : DrawsSpec.reciprocalPrimeIntervalStatement :=
  PrimeCounts.reciprocalPrimeInterval

theorem memBins : DrawsSpec.memBinsStatement :=
  CodingDraws.memBins

theorem memBinPrimes : DrawsSpec.memBinPrimesStatement :=
  CodingDraws.memBinPrimes

theorem memAuxiliaryPrimes : DrawsSpec.memAuxiliaryPrimesStatement :=
  CodingDraws.memAuxiliaryPrimes

theorem multiplierLawZero : DrawsSpec.multiplierLawZeroStatement :=
  CodingDraws.multiplierLawZero

theorem auxiliaryLawSingleton : DrawsSpec.auxiliaryLawSingletonStatement :=
  CodingDraws.auxiliaryLawSingleton

theorem singleMarkLawZero : DrawsSpec.singleMarkLawZeroStatement :=
  CodingDraws.singleMarkLawZero

theorem singleMarkLawPositive : DrawsSpec.singleMarkLawPositiveStatement :=
  CodingDraws.singleMarkLawPositive

theorem valuationNatCorrect : DrawsSpec.valuationNatCorrectStatement :=
  CodingDraws.valuationNatCorrect

theorem translatedCoordinatesNonzero : DrawsSpec.translatedCoordinatesNonzeroStatement :=
  CodingDraws.translatedCoordinatesNonzero

theorem validDraws : DrawsSpec.validDrawsStatement :=
  CodingBins.validDraws

theorem separatedPrimes : DrawsSpec.separatedPrimesStatement :=
  CodingBins.separatedPrimes

theorem binCountLimit : DrawsSpec.binCountLimitStatement :=
  CodingBins.binCountLimit

theorem binSizeBounds : DrawsSpec.binSizeBoundsStatement :=
  CodingBins.binSizeBounds

theorem binsOutgrowWalk : DrawsSpec.binsOutgrowWalkStatement :=
  CodingBins.binsOutgrowWalk

theorem primeDrawBound : DrawsSpec.primeDrawBoundStatement :=
  CodingBins.primeDrawBound

theorem pairComparison : DrawsSpec.pairComparisonStatement :=
  CodingBins.pairComparison

theorem poolMassLimit : DrawsSpec.poolMassLimitStatement :=
  CodingBins.poolMassLimit

theorem middleMassLimit : DrawsSpec.middleMassLimitStatement :=
  CodingBins.middleMassLimit

theorem poolProductLimit : DrawsSpec.poolProductLimitStatement :=
  CodingBins.poolProductLimit

theorem multiplierSizes : DrawsSpec.multiplierSizesStatement :=
  CodingBins.multiplierSizes

theorem dilation : DrawsSpec.dilationStatement :=
  CodingScores.dilation

theorem markMoment : DrawsSpec.markMomentStatement :=
  CodingScores.markMoment

theorem localMomentBound : DrawsSpec.localMomentBoundStatement :=
  CodingScores.localMomentBound

theorem momentProduct : DrawsSpec.momentProductStatement :=
  CodingScores.momentProduct


private theorem bin_index_eq {p : Nat.Primes} {i j : ℕ}
    (hi : p ∈ binPrimes i) (hj : p ∈ binPrimes j) : i = j := by
  obtain ⟨hil, hiu⟩ := (memBinPrimes i p).mp hi
  obtain ⟨hjl, hju⟩ := (memBinPrimes j p).mp hj
  have excludes_lt {a b : ℕ} (ha : p.val ≤ 2 ^ (a + 1)) (hb : 2 ^ b < p.val) :
      ¬ a < b :=
    fun hab => hb.not_ge (ha.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hab)))
  exact le_antisymm (not_lt.mp (excludes_lt hju hil)) (not_lt.mp (excludes_lt hiu hjl))

theorem stepLawSingleton : DrawsSpec.stepLawSingletonStatement := by
  intro H C i hi p hp
  rw [stepLaw, Measure.finsetSum_apply]
  · rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Measure.smul_apply, primeLawInBin, Measure.uniformOfFinset_apply_singleton_of_mem hp]
      rfl
    · intro j _ hji
      have hn : p ∉ binPrimes j := fun hj => hji (bin_index_eq hj hp)
      rw [Measure.smul_apply, primeLawInBin, Measure.uniformOfFinset_apply_singleton_of_notMem hn,
        smul_zero]

theorem auxiliaryFactor : DrawsSpec.auxiliaryFactorStatement :=
  CodingDraws.memAuxiliaryFactors

theorem multiplierSupport : DrawsSpec.multiplierSupportStatement := by
  intro C D hD hC
  filter_upwards [validDraws C D hD hC] with H h j hj
  exact CodingDraws.multiplierLaw_ae_admissible hj h.1 h.2.1

private theorem logHeight_eventually_ge_one :
    ∀ᶠ H : ℕ in atTop, 1 ≤ logHeight H :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1

theorem markSupport : DrawsSpec.markSupportStatement := by
  intro C D hD _
  filter_upwards [logHeight_eventually_ge_one] with H hL
  let μ := singleMarkLaw H D
  let : IsProbabilityMeasure μ :=
    CodingDraws.singleMarkLawProbability H D (CodingDraws.markProbability_mem_Icc hL hD)
  have hμ : ∀ᵐ a ∂μ, a ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change singleMarkLaw H D (Set.Icc (0 : ℝ) 1)ᶜ = 0
    have hs : MeasurableSet (Set.Icc (0 : ℝ) 1)ᶜ := measurableSet_Icc.compl
    have hrestrict : uniformUnit (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [uniformUnit, Measure.restrict_apply hs]
      have he : (Set.Icc (0 : ℝ) 1)ᶜ ∩ Set.Ioo 0 1 = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ha => ha.1 (Set.Ioo_subset_Icc_self ha.2)
      rw [he, measure_empty]
    rw [singleMarkLaw, Measure.add_apply _ _ _, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ hs, hrestrict]
    simp
  apply ae_all_iff.mpr
  intro p
  have he := measurePreserving_eval (fun _ : pool H C => μ) p
  apply (ae_map_iff he.measurable.aemeasurable measurableSet_Icc).mp
  change ∀ᵐ a ∂Measure.map (Function.eval p) (Measure.pi fun _ : pool H C => μ),
    a ∈ Set.Icc (0 : ℝ) 1
  rw [he.map_eq]
  exact hμ

theorem scoreIncrement : DrawsSpec.scoreIncrementStatement := by
  intro H C
  filter_upwards [translatedCoordinatesNonzero] with z hz i w hw p
  exact dilation H C w hw p _ (fun q => hz i q.val)

theorem scoreChange : DrawsSpec.scoreChangeStatement := by
  classical
  intro H C w w' p hw z
  unfold score
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
  · rw [add_sub_add_right_eq_sub]
    split <;> simp
  · intro q _ hq
    rw [hw q hq, sub_self]
  · simp

theorem scoreMomentBound : DrawsSpec.scoreMomentBoundStatement := by
  obtain ⟨K, hK, h⟩ := CodingScores.momentBound
  refine ⟨K, hK, fun C D hD hC => ?_⟩
  filter_upwards [h C D hD hC, logHeight_eventually_ge_one] with H hH hL
  have hpos : 0 < logHeight H := zero_lt_one.trans_le hL
  have he (t : ℝ) : logHeight H ^ (D * t) = Real.exp (D * logLogHeight H * t) := by
    rw [Real.rpow_def_of_pos hpos, logLogHeight]
    congr 1
    ring
  simp_rw [he]
  exact hH

end

end ShiftLimits.Coding.Draws
