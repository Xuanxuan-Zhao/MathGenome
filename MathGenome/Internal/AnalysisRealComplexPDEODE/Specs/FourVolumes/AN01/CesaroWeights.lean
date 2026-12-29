import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def cesaroWeightMass : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    (∀ n : ℕ, 0 ≤ (1 - r)^2 * ((n : ℝ) + 1) * r^n) ∧
    HasSum (fun n : ℕ => (1 - r)^2 * ((n : ℝ) + 1) * r^n) 1

def realCesaroWeights : Prop :=
  ∀ (a : ℕ → ℝ), (∃ C : ℝ, ∀ n, ‖realSeriesCesaroMean a n‖ ≤ C) →
    ∀ r : ℝ, 0 < r → r < 1 →
    RealSeriesAbsolutelyConverges (fun n => ((n : ℝ) + 1) * realSeriesCesaroMean a n * r^n) ∧
    RealSeriesAbsolutelyConverges (fun n => realPartialSum a n * r^n) ∧
    RealSeriesAbsolutelyConverges (fun n => a n * r^n) ∧
    RealSeriesHasSum (fun n => a n * r^n)
      ((1 - r)^2 * ∑' n : ℕ, ((n : ℝ) + 1) * realSeriesCesaroMean a n * r^n)

def complexCesaroWeights : Prop :=
  ∀ (a : ℕ → ℂ), (∃ C : ℝ, ∀ n, ‖complexSeriesCesaroMean a n‖ ≤ C) →
    ∀ r : ℝ, 0 < r → r < 1 →
    ComplexSeriesAbsolutelyConverges (fun n => ((n : ℂ) + 1) * complexSeriesCesaroMean a n * (r : ℂ)^n) ∧
    ComplexSeriesAbsolutelyConverges (fun n => complexPartialSum a n * (r : ℂ)^n) ∧
    ComplexSeriesAbsolutelyConverges (fun n => a n * (r : ℂ)^n) ∧
    ComplexSeriesHasSum (fun n => a n * (r : ℂ)^n)
      ((1 - (r : ℂ))^2 * ∑' n : ℕ, ((n : ℂ) + 1) * complexSeriesCesaroMean a n * (r : ℂ)^n)

end Specs.FourVolumes.AN01
