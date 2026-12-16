import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.AveragedWeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame

open Filter MeasureTheory

namespace ShiftLimits.Coding.AveragedWeights

open OrdinaryV89
open CodingModelSpec CodingTableSpec
open ShiftLimits.Coding.AveragedWeightsSpec

theorem samplingLaw : samplingLawStatement := by
  intro κ hκ hκ'
  filter_upwards [CodingTable.tableLawEventuallyNormalized κ hκ hκ'] with n hmass
  intro Ω _ P T
  let M (t : ℝ) := if h : 0 < t then P.M ⟨t, h⟩ else 0
  have hscale (a : Table κ n) : 0 < scale a := by
    unfold scale
    positivity
  have hprefix (a : Table κ n) :
      M (scale a * T.val) = P.M (scaleCutoff (CodingSameSpec.positiveNat (scale a)) T) := by
    have ht : 0 < (scale a : ℝ) * T.val :=
      mul_pos (Nat.cast_pos.mpr (hscale a)) T.property
    have hp : (CodingSameSpec.positiveNat (scale a)).val = scale a :=
      max_eq_right (hscale a)
    change (if h : 0 < (scale a : ℝ) * T.val then P.M ⟨_, h⟩ else 0) = _
    rw [dite_eq_left ht]
    congr 1
    apply Subtype.ext
    change (scale a : ℝ) * T.val =
      ((CodingSameSpec.positiveNat (scale a)).val : ℝ) * T.val
    rw [hp]
  change jointLaw M T.val Set.univ = 1 ∧ _
  refine ⟨CodingTable.jointLawNormalized κ n M T.val hmass (fun a => ?_), ?_⟩
  · rw [hprefix]
    exact (P.probability _).measure_univ
  · intro a S hS
    change jointLaw M T.val ({a} ×ˢ S) = _
    rw [CodingTable.jointLawSlice κ n M T.val a S hS, hprefix]

theorem conditionalMean : conditionalMeanStatement :=
  CodingSame.conditionalMean

theorem dependent : dependentStatement :=
  CodingSame.dependent

theorem secondMoment : secondMomentStatement :=
  CodingAveragedWeights.secondMoment

theorem separatedMoment : separatedMomentStatement :=
  CodingSame.separatedMoment

theorem sameSample : sameSampleStatement :=
  CodingSame.sameSample

theorem allowedRows : allowedRowsStatement :=
  CodingSame.allowedRows

end ShiftLimits.Coding.AveragedWeights
