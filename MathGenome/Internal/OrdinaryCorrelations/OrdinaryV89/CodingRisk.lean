import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRisk
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingObservable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory

namespace OrdinaryV89.CodingRisk

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec

noncomputable section

abbrev offsetLaw : Measure ℝ := CodingRiskSpec.offsetLaw
abbrev windowSampleLaw {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω)
    (k : Cutoff) (H : ℕ) (C₀ D₀ : ℝ) : Measure (Ω × Marks H C₀ × ℝ) :=
  CodingRiskSpec.windowSampleLaw P k H C₀ D₀
abbrev window : windowType := @CodingRiskSpec.window
abbrev positionScore : positionScoreType := @CodingRiskSpec.positionScore
abbrev revealedIndices : revealedIndicesType := @CodingRiskSpec.revealedIndices
abbrev finiteInformation : finiteInformationType :=
  @CodingRiskSpec.finiteInformation
abbrev revelationInformation : revelationInformationType :=
  @CodingRiskSpec.revelationInformation
abbrev finitePrediction : finitePredictionType := @CodingRiskSpec.finitePrediction
abbrev finiteRisk : finiteRiskType := @CodingRiskSpec.finiteRisk
abbrev risk : riskType := @CodingRiskSpec.risk
abbrev integratedRisk : integratedRiskType := @CodingRiskSpec.integratedRisk
abbrev scoreLevels : scoreLevelsType := @CodingRiskSpec.scoreLevels
abbrev orderedScores : orderedScoresType := @CodingRiskSpec.orderedScores
abbrev scoreGroup : scoreGroupType := @CodingRiskSpec.scoreGroup
abbrev riskDrop : riskDropType := @CodingRiskSpec.riskDrop
abbrev groupPrimes : groupPrimesType := @CodingRiskSpec.groupPrimes
abbrev markCost : markCostType := @CodingRiskSpec.markCost

theorem mem_window : windowMemStatement := by
  intro Ω mΩ P H y ξ i
  rw [CodingRiskSpec.window, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

theorem zero_mem_window : zeroMemWindowStatement := by
  intro Ω mΩ P H y ξ hH hu hξ
  rw [mem_window, Int.cast_zero]
  have hlength : 0 < (H : ℝ) * P.u y := mul_pos (Nat.cast_pos.mpr hH) hu
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlength.le) hξ.1,
    mul_pos hlength (sub_pos.mpr hξ.2)⟩

theorem offsetLaw_probability : IsProbabilityMeasure offsetLaw := by
  constructor
  simp [CodingRiskSpec.offsetLaw, Real.volume_Ico]

theorem offsetLaw_ae_mem : ∀ᵐ ξ ∂offsetLaw, ξ ∈ Set.Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

variable {Ω : Type*} [MeasurableSpace Ω]

theorem prefix_ae_u_pos (P : PrefixModel Ω) (k : Cutoff) :
    ∀ᵐ y ∂P.M k, 0 < P.u y := by
  have hm : Measurable fun y => (P.u y, P.z y) := P.measurable_u.prodMk P.measurable_z
  apply ae_of_ae_map hm.aemeasurable
    (p := fun a : ℝ × ProfiniteInt => 0 < a.1)
  rw [P.joint_law k, ae_iff]
  have hset : {a : ℝ × ProfiniteInt | ¬ 0 < a.1} =
      Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ProfiniteInt) := by
    ext a
    simp [not_lt]
  rw [hset, Measure.prod_prod]
  have hdisj : Set.Iic (0 : ℝ) ∩ Set.Ioc 0 k.val = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    exact fun h => (not_lt_of_ge h.1) h.2.1
  simp [uniformPrefix, ProbabilityTheory.cond, Measure.restrict_apply measurableSet_Iic, hdisj]

theorem zero_mem_window_ae (P : PrefixModel Ω) (k : Cutoff) {H : ℕ} (hH : 0 < H) :
    ∀ᵐ y ∂P.M k, ∀ ξ ∈ Set.Ico (0 : ℝ) 1, (0 : ℤ) ∈ window P H y ξ := by
  filter_upwards [prefix_ae_u_pos P k] with y hy ξ hξ
  exact zero_mem_window P H y ξ hH hy hξ

theorem finiteInformation_le_completed {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (A : Finset ℤ) :
    finiteInformation O H A ≤ P.toPrefixData.completedSpace := by
  refine sup_le (CodingModel.information_le_completed P.toPrefixData H) ?_
  refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr ?_
  exact (CodingObservable.letter_properties O i.val).1

/-- The error being conditioned on the initial information is integrable, even
when the target is outside the set of reported letters. -/
theorem integrable_finitePrediction_error {P : PrefixModel Ω} (O : Observable P)
    (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    Integrable (fun y => (letter O j y - finitePrediction O H j A y) ^ 2)
      P.toPrefixData.reference.completion := by
  let μ := P.toPrefixData.reference.completion
  have hfinite : IsFiniteMeasure μ := ⟨by
    change P.toPrefixData.reference Set.univ < ⊤
    rw [(CodingModel.reference_probability P.toPrefixData).measure_univ]
    exact ENNReal.one_lt_top⟩
  have hj := CodingObservable.letter_properties O j
  have hmeas : AEStronglyMeasurable[P.toPrefixData.completedSpace] (letter O j) μ :=
    hj.1.measurable'.aestronglyMeasurable
  have hletter : MemLp (letter O j) 2 μ :=
    @MemLp.of_bound Ω ℝ P.toPrefixData.completedSpace 2 μ _ hfinite _ hmeas 1
      (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hj.2.2 y)
  have hpred : MemLp (finitePrediction O H j A) 2 μ :=
    hletter.condExp (by norm_num)
  have hdiff := hletter.sub hpred
  simpa only [pow_two, Pi.mul_def, Pi.sub_def] using hdiff.integrable_mul hdiff

theorem scoreGroup_nonempty_iff (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (y : Ω) (ξ s : ℝ) :
    (scoreGroup P H C₀ w y ξ s).Nonempty ↔ s ∈ scoreLevels P H C₀ w y ξ := by
  classical
  simp only [Finset.Nonempty, CodingRiskSpec.scoreGroup, CodingRiskSpec.scoreLevels,
    Finset.mem_filter, Finset.mem_image]

theorem markCost_eq_zero_of_nonpos {P : PrefixModel Ω} (O : Observable P)
    {H : ℕ} {C₀ : ℝ} (w : Marks H C₀) (p : pool H C₀) (h : w p ≤ 0) (y : Ω) (ξ : ℝ) :
    markCost O H C₀ w p y ξ = 0 := by
  classical
  have hh (s : ℝ) : p ∉ groupPrimes P H C₀ w y ξ s := by
    change p ∉ CodingRiskSpec.groupPrimes P H C₀ w y ξ s
    unfold CodingRiskSpec.groupPrimes
    split <;> simp [not_lt_of_ge h]
  simp [markCost, CodingRiskSpec.markCost, fun s => show p ∉ CodingRiskSpec.groupPrimes P H C₀ w y ξ s from hh s]

end
end OrdinaryV89.CodingRisk
