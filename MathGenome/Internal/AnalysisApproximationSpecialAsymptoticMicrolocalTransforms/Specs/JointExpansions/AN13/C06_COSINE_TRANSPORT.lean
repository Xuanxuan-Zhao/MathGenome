import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ArcsineLift
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_PERIODIC_INVERSE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_PERIODIC_JACKSON

open MeasureTheory
open scoped ENNReal
namespace JointExpansions.AN13.Expected
open Specs.JointExpansions.AN13.Periodic

def angularBounds (r : ℕ) (A B : ℝ) (E : ℕ → ℝ) (ω : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → E n ≤ A * ω (1 / n)) ∧
  (∀ n : ℕ, 1 ≤ n → ω (1 / n) ≤ B * (1 / (n : ℝ)) ^ r *
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) * E k) ∧
  ∀ α : ℝ, 0 < α → α < r → inverseRates α E ω

def cosineEstimates : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    (∀ f : C(CosInterval, ℝ), angularBounds r A B
      (fun k => algebraicErrorSup k f) (modulusSup r (cosineLift ℝ f))) ∧
    (∀ f : C(CosInterval, ℂ), angularBounds r A B
      (fun k => algebraicErrorSup k f) (modulusSup r (cosineLift ℂ f))) ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)],
      (∀ f : Lp ℝ p arcsineMeasure, angularBounds r A B
        (fun k => algebraicErrorLp p arcsineMeasure k f) (modulusLp p r (cosineLiftLp ℝ p f))) ∧
      (∀ f : Lp ℂ p arcsineMeasure, angularBounds r A B
        (fun k => algebraicErrorLp p arcsineMeasure k f) (modulusLp p r (cosineLiftLp ℂ p f)))

def cosineStep : Prop :=
  ∀ θ h : ℝ, |Real.cos (θ + h) - Real.cos θ| ≤
    |h| * Real.sqrt (1 - Real.cos θ ^ 2) + h ^ 2 / 2

def cosineTransport : Prop :=
  realCosineErrorLp ∧ complexCosineErrorLp ∧ realCosineErrorSup ∧ complexCosineErrorSup ∧
  cosineEstimates ∧ cosineStep

end JointExpansions.AN13.Expected
