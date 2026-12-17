import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BScoreBounds
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BScores
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ScoreDraws

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ArithmeticShiftLaws.BScoreBounds

open BScoreBoundsSpecs BScores
open ComplexShiftLimits.Companion
open OrdinaryV89

theorem dyadicPrimes : dyadicPrimesStatement :=
  ShiftLimits.Coding.Draws.dyadicPrimesHalfOpen

theorem reciprocalPrimeInterval : reciprocalPrimeIntervalStatement :=
  ShiftLimits.Coding.Draws.reciprocalPrimeInterval

theorem lawsProbability : lawsProbabilityStatement := by
  intro C D h
  filter_upwards [ScoreDraws.validDraws C D h.1 h.2, ScoreDraws.productLawsProbability C D h]
    with H hv hp
  obtain ⟨hBins, hPrimes, hFactors, hStep, hMultiplier, hAux, hSingle, hJoint⟩ := hv
  obtain ⟨hBinLaw, hPrimeLaw, hSteps, hMarks⟩ := hp
  exact ⟨hBins, hPrimes, hFactors, hBinLaw, hPrimeLaw, hStep, hAux, hSingle, hMarks,
    fun j => ⟨hSteps j, hMultiplier j, hJoint j⟩⟩

theorem multiplierSupport : multiplierSupportStatement := by
  intro C D h
  exact ScoreDraws.multiplierSupport C D h.1 h.2

theorem auxiliarySupport : auxiliarySupportStatement := by
  intro H
  change ∀ᵐ d ∂CodingDrawsSpec.auxiliaryLaw H, d ∈ CodingDrawsSpec.auxiliaryFactors H
  unfold CodingDrawsSpec.auxiliaryLaw
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro d hd
  exact Measure.ae_smul_measure (by simpa using hd) _

theorem markSupport : markSupportStatement := by
  intro H C D
  let μ := singleMarkLaw H D
  let : IsFiniteMeasure μ := by
    constructor
    simp [μ, OrdinaryV89.CodingDrawsSpec.singleMarkLaw,
      OrdinaryV89.CodingDrawsSpec.uniformUnit, Real.volume_Ioo]
  have hs : MeasurableSet {a : ℝ | a = 0 ∨ a ∈ Set.Ioo 0 1} :=
    (measurableSet_singleton (0 : ℝ)).union measurableSet_Ioo
  have hμ : ∀ᵐ a ∂μ, a = 0 ∨ a ∈ Set.Ioo 0 1 := by
    change ∀ᵐ a ∂(ENNReal.ofReal (1 - markProbability H D) • Measure.dirac 0 +
      ENNReal.ofReal (markProbability H D) • volume.restrict (Set.Ioo 0 1)),
      a = 0 ∨ a ∈ Set.Ioo 0 1
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hs).2 (Or.inl rfl)) _,
      Measure.ae_smul_measure
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ ha => Or.inr ha) _⟩
  change ∀ᵐ w ∂Measure.pi (fun _ : pool H C => μ), ∀ p, w p = 0 ∨ w p ∈ Set.Ioo 0 1
  apply ae_all_iff.mpr
  intro p
  have he : Tendsto (Function.eval p) (ae (Measure.pi fun _ : pool H C => μ)) (ae μ) :=
    Measure.tendsto_eval_ae_ae
  exact he.eventually (p := fun a : ℝ => a = 0 ∨ a ∈ Set.Ioo 0 1) hμ

theorem separatedPrimes : separatedPrimesStatement := by
  intro C D h
  exact ScoreDraws.separatedPrimes C D h.1 h.2

theorem primeRangesEscape : primeRangesEscapeStatement :=
  ScoreDraws.primeRangesEscape

theorem binCountLimit : binCountLimitStatement := by
  intro C D h
  exact ScoreDraws.binCountLimit C D h.1 h.2

theorem binCountBounds : binCountBoundsStatement := by
  intro C D h
  have hc : 0 < C := by linarith [h.1, h.2]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C / (2 * Real.log 2), 2 * C / Real.log 2, by positivity, by positivity, ?_⟩
  have hl : Tendsto logLogHeight atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr := binCountLimit C D h
  filter_upwards [hl.eventually_gt_atTop 0, hr.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
    hr.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)] with H hH hlo hhi
  have hden : 0 < C * logLogHeight H / Real.log 2 := by positivity
  constructor
  · calc
      C / (2 * Real.log 2) * logLogHeight H =
          (1 / 2 : ℝ) * (C * logLogHeight H / Real.log 2) := by ring
      _ ≤ (binCount H C : ℝ) := le_of_lt ((lt_div_iff₀ hden).mp hlo)
  · calc
      (binCount H C : ℝ) ≤ 2 * (C * logLogHeight H / Real.log 2) :=
        le_of_lt ((div_lt_iff₀ hden).mp hhi)
      _ = 2 * C / Real.log 2 * logLogHeight H := by ring

theorem poolMassLimit : poolMassLimitStatement := by
  intro C D h
  exact ScoreDraws.poolMassLimit C D h.1 h.2

theorem primeDrawBound : primeDrawBoundStatement := by
  obtain ⟨K, hK, h⟩ := ScoreDraws.primeDrawBound
  exact ⟨K, hK, fun C D hCD => h C D hCD.1 hCD.2⟩

theorem multiplierSizes : multiplierSizesStatement := by
  intro C D h
  exact ScoreDraws.multiplierSizes C D h.1 h.2

theorem scoreIncrement : scoreIncrementStatement :=
  ShiftLimits.Coding.Draws.dilation

theorem scoreIncrementHaar : scoreIncrementHaarStatement :=
  ScoreDraws.scoreIncrement

theorem scoreChange : scoreChangeStatement :=
  ScoreDraws.scoreChange

theorem scoreMomentBound : scoreMomentBoundStatement := by
  obtain ⟨K, hK, h⟩ := ScoreDraws.scoreMomentBound
  exact ⟨K, hK, fun C D hCD => h C D hCD.1 hCD.2⟩

end ArithmeticShiftLaws.BScoreBounds
