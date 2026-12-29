import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicError
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.CosineSpace
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace JointExpansions.AN13
open Specs.JointExpansions.AN13.Periodic

def arcsineMeasure : Measure CosInterval := haar.map cosPoint

theorem cosPoint_preserving : MeasurePreserving cosPoint haar arcsineMeasure :=
  ⟨cosPoint.continuous.measurable, rfl⟩

instance : IsProbabilityMeasure arcsineMeasure :=
  ⟨by rw [arcsineMeasure, Measure.map_apply cosPoint.continuous.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩

def cosineLiftLp (𝕂 : Type) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] :
    Lp 𝕂 p arcsineMeasure →ₗᵢ[𝕂] XLp 𝕂 p :=
  Lp.compMeasurePreservingₗᵢ 𝕂 cosPoint cosPoint_preserving

namespace Expected

def arcsineDensity : Prop :=
  arcsineMeasure.map (Subtype.val : CosInterval → ℝ) =
    (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (1 / (Real.pi * Real.sqrt (1 - x ^ 2))))

def cosineLiftLp_ae : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)]
    (f : Lp 𝕂 p arcsineMeasure), cosineLiftLp 𝕂 p f =ᵐ[haar] fun x => f (cosPoint x)

def realCosineErrorLp : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (n : ℕ) (f : Lp ℝ p arcsineMeasure),
    algebraicErrorLp p arcsineMeasure n f = realErrorLp p n (cosineLiftLp ℝ p f)

def realCosineErrorSup : Prop :=
  ∀ (n : ℕ) (f : C(CosInterval, ℝ)),
    algebraicErrorSup n f = realErrorSup n (cosineLift ℝ f)

def complexCosineErrorLp : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (n : ℕ) (f : Lp ℂ p arcsineMeasure),
    algebraicErrorLp p arcsineMeasure n f = complexErrorLp p n (cosineLiftLp ℂ p f)

def complexCosineErrorSup : Prop :=
  ∀ (n : ℕ) (f : C(CosInterval, ℂ)),
    algebraicErrorSup n f = complexErrorSup n (cosineLift ℂ f)

end Expected
end JointExpansions.AN13
