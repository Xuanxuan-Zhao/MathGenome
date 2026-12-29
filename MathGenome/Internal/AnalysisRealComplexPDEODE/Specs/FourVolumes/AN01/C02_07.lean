import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realGeometricRemainder : Prop :=
  ∀ (a : ℕ → ℝ) (N : ℕ) (q : ℝ), 0 ≤ q → q < 1 →
    (∀ n ≥ N, |a (n+1)| ≤ q * |a n|) →
    RealSeriesAbsolutelyConverges a ∧ ∃ S : ℝ, RealSeriesHasSum a S ∧
      ∀ j : ℕ, |S - realPrefixValue a (N+j)| ≤ q^j * |a N| / (1-q) ∧
        |S - realPrefixValue a (N+j)| ≤ |a (N+j)| / (1-q)

def realGeometricSharpness : Prop :=
  ∀ q : ℝ, 0 ≤ q → q < 1 →
    ∃ (a : ℕ → ℝ) (S : ℝ), (∀ n : ℕ, |a (n+1)| ≤ q * |a n|) ∧
      RealSeriesHasSum a S ∧ |a 0| = 1 ∧
      |S - realPrefixValue a 0| = 1 / (1-q)

def complexGeometricRemainder : Prop :=
  ∀ (a : ℕ → ℂ) (N : ℕ) (q : ℝ), 0 ≤ q → q < 1 →
    (∀ n ≥ N, ‖a (n+1)‖ ≤ q * ‖a n‖) →
    ComplexSeriesAbsolutelyConverges a ∧ ∃ S : ℂ, ComplexSeriesHasSum a S ∧
      ∀ j : ℕ, ‖S - complexPrefixValue a (N+j)‖ ≤ q^j * ‖a N‖ / (1-q) ∧
        ‖S - complexPrefixValue a (N+j)‖ ≤ ‖a (N+j)‖ / (1-q)

def complexGeometricSharpness : Prop :=
  ∀ q : ℝ, 0 ≤ q → q < 1 →
    ∃ (a : ℕ → ℂ) (S : ℂ), (∀ n : ℕ, ‖a (n+1)‖ ≤ q * ‖a n‖) ∧
      ComplexSeriesHasSum a S ∧ ‖a 0‖ = 1 ∧
      ‖S - complexPrefixValue a 0‖ = 1 / (1-q)

end Specs.FourVolumes.AN01
