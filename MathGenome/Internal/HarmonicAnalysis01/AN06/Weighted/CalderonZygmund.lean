import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.CalderonZygmund
import Mathlib.Analysis.Normed.Operator.NNNorm

import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.HomogeneousPrincipalValues
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularMaximalTruncation
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularOperator
open MeasureTheory
open scoped ENNReal

namespace AN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.Weighted

theorem weightedCalderonZygmund_conditional
    (hHomogeneous : HomogeneousWeightedPrincipalValues)
    (hMaximal : SingularMaximalTruncationBound)
    (hRadial : SingularWeightedRadialTruncation)
    (hExtension : SingularOperatorExtension) : WeightedCalderonZygmund := by
  refine ⟨?_, hHomogeneous⟩
  intro d hd T K α A hK p w hp hw
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  obtain ⟨S, hS, hUnique⟩ := hExtension hd T K α A hK p w hp hw
  obtain ⟨C, hC⟩ := hMaximal hd T K α A hK p w hp hw
  refine ⟨S, hS, hUnique, ‖S‖₊ + C, ?_⟩
  intro f hf
  obtain ⟨hMeasurable, hMaximalBound⟩ := hC f hf
  refine ⟨hRadial hd T K α A hK p w hp hw f hf, hMeasurable, ?_⟩
  have hOperatorBound :
      weightedLpNormValue p w (S (hf.toLp f) : Point d → ℂ) ≤
        (‖S‖₊ : ℝ≥0∞) * weightedLpNormValue p w f := by
    simpa only [enorm_eq_nnnorm S, Lp.enorm_def, weightedLpNormValue,
      eLpNorm_congr_ae hf.coeFn_toLp]
      using S.le_opENorm (hf.toLp f)
  calc
    _ ≤ (‖S‖₊ : ℝ≥0∞) * weightedLpNormValue p w f +
          (C : ℝ≥0∞) * weightedLpNormValue p w f := add_le_add hOperatorBound hMaximalBound
    _ = _ := by rw [ENNReal.coe_add, add_mul]

end AN06.Weighted

theorem _root_.«AN06».«Weighted».«weightedCalderonZygmund» : _root_.«Specs».«AN06».«Weighted».«WeightedCalderonZygmund» :=
  @_root_.«AN06».«Weighted».«weightedCalderonZygmund_conditional» (@_root_.«AN06».«Weighted».«homogeneousWeightedPrincipalValues») (@_root_.«AN06».«Weighted».«singularMaximalTruncationBound») (@_root_.«AN06».«Weighted».«singularWeightedRadialTruncation») (@_root_.«AN06».«Weighted».«singularOperatorExtension»)
