import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreDraws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ScoreData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Draws

import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory OrdinaryV89
open scoped ENNReal

namespace ComplexShiftLimits.Companion.ScoreDraws

open ScoreData

theorem stepLawSingleton : ScoreDrawsSpec.stepLawSingletonStatement :=
  ShiftLimits.Coding.Draws.stepLawSingleton

theorem validDraws : ScoreDrawsSpec.validDrawsStatement :=
  CodingBins.validDraws

private theorem uniformProbability {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Finset α} (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  classical
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, Finset.card_ne_zero.mpr hs]

theorem productLawsProbability : ScoreDrawsSpec.productLawsProbabilityStatement := by
  intro C D h
  filter_upwards [validDraws C D h.1 h.2] with H hH
  obtain ⟨hb, hp, _, hStep, _, _, hMark, _⟩ := hH
  refine ⟨uniformProbability hb, fun i hi => uniformProbability (hp i hi), ?_, ?_⟩
  · intro j
    let : IsProbabilityMeasure (stepLaw H C) := hStep
    change IsProbabilityMeasure (Measure.pi fun _ : Fin j => stepLaw H C)
    infer_instance
  · let : IsProbabilityMeasure (singleMarkLaw H D) := hMark
    change IsProbabilityMeasure (Measure.pi fun _ : pool H C => singleMarkLaw H D)
    infer_instance

theorem auxiliaryFactor : ScoreDrawsSpec.auxiliaryFactorStatement :=
  ShiftLimits.Coding.Draws.auxiliaryFactor

theorem auxiliaryLawSingleton : ScoreDrawsSpec.auxiliaryLawSingletonStatement :=
  CodingDraws.auxiliaryLawSingleton

theorem multiplierSupport : ScoreDrawsSpec.multiplierSupportStatement :=
  ShiftLimits.Coding.Draws.multiplierSupport

theorem singleMarkLawZero : ScoreDrawsSpec.singleMarkLawZeroStatement :=
  CodingDraws.singleMarkLawZero

theorem singleMarkLawPositive : ScoreDrawsSpec.singleMarkLawPositiveStatement :=
  CodingDraws.singleMarkLawPositive

theorem markSupport : ScoreDrawsSpec.markSupportStatement :=
  ShiftLimits.Coding.Draws.markSupport

theorem separatedPrimes : ScoreDrawsSpec.separatedPrimesStatement :=
  CodingBins.separatedPrimes

theorem primeRangesEscape : ScoreDrawsSpec.primeRangesEscapeStatement := by
  intro C D h B
  classical
  let F : Finset Nat.Primes := (Finset.range (B + 1)).subtype Nat.Prime
  filter_upwards [separatedPrimes C D h.1 h.2 F] with H hH p hp
  by_contra! hpB
  have hpF : p ∈ F := Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hpB))
  exact Finset.disjoint_left.mp hH.2.1 hp hpF

theorem binCountLimit : ScoreDrawsSpec.binCountLimitStatement :=
  CodingBins.binCountLimit

theorem binSizeBounds : ScoreDrawsSpec.binSizeBoundsStatement :=
  CodingBins.binSizeBounds

theorem binsOutgrowWalk : ScoreDrawsSpec.binsOutgrowWalkStatement :=
  CodingBins.binsOutgrowWalk

open private walk_mul_log_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScores in
theorem binSizeRatioDiverges : ScoreDrawsSpec.binSizeRatioDivergesStatement := by
  intro C D h A
  have hC : 0 < C := by linarith [h.1, h.2]
  have hWalk := (walk_mul_log_atTop hC).eventually_gt_atTop 0
  filter_upwards [hWalk, binsOutgrowWalk C D h.1 h.2 A] with H hpos hbound
  have hm : 0 < walkLength H C := Nat.pos_of_ne_zero (by
    intro hm
    rw [show CodingDrawsSpec.walkLength H C = 0 from hm, Nat.cast_zero, zero_mul] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos)
  exact ⟨hm, fun i hi => (lt_div_iff₀ (Nat.cast_pos.mpr hm)).mpr (hbound i hi)⟩

theorem primeDrawBound : ScoreDrawsSpec.primeDrawBoundStatement :=
  CodingBins.primeDrawBound

theorem poolMassLimit : ScoreDrawsSpec.poolMassLimitStatement :=
  CodingBins.poolMassLimit

theorem middleMassLimit : ScoreDrawsSpec.middleMassLimitStatement :=
  CodingBins.middleMassLimit

theorem poolProductLimit : ScoreDrawsSpec.poolProductLimitStatement :=
  CodingBins.poolProductLimit

theorem auxiliaryMassLimit : ScoreDrawsSpec.auxiliaryMassLimitStatement :=
  CodingBins.auxiliaryMassLimit

theorem multiplierSizes : ScoreDrawsSpec.multiplierSizesStatement :=
  CodingBins.multiplierSizes

theorem finiteValuationDomain : ScoreDrawsSpec.finiteValuationDomainStatement :=
  CodingDraws.translatedCoordinatesNonzero

theorem scoreIncrement : ScoreDrawsSpec.scoreIncrementStatement :=
  ShiftLimits.Coding.Draws.scoreIncrement

theorem scoreChange : ScoreDrawsSpec.scoreChangeStatement :=
  ShiftLimits.Coding.Draws.scoreChange

theorem scoreMomentBound : ScoreDrawsSpec.scoreMomentBoundStatement :=
  ShiftLimits.Coding.Draws.scoreMomentBound

end ComplexShiftLimits.Companion.ScoreDraws
