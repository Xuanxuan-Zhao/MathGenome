import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realSeriesTailCriterion : Prop :=
  ∀ a : ℕ → ℝ,
    RealSeriesConverges a ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ p,
        |∑ n ∈ Finset.Icc p q, a n| < ε

def realSeriesTermLimit : Prop :=
  ∀ a : ℕ → ℝ,
    RealSeriesConverges a → RealSequenceConverges a 0

def realAbsoluteConvergence : Prop :=
  ∀ a : ℕ → ℝ,
    RealSeriesAbsolutelyConverges a → RealSeriesConverges a

def realAbsoluteRemainder : Prop :=
  ∀ a : ℕ → ℝ,
    ∀ S : ℝ, RealSeriesAbsolutelyConverges a → RealSeriesHasSum a S →
      ∀ N : ℕ, ∃ A : ℝ, RealSeriesHasSum (fun n => |a (n + N)|) A ∧
        |S - realPrefixValue a N| ≤ A

def complexSeriesTailCriterion : Prop :=
  ∀ a : ℕ → ℂ,
    ComplexSeriesConverges a ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ p,
        ‖∑ n ∈ Finset.Icc p q, a n‖ < ε

def complexSeriesTermLimit : Prop :=
  ∀ a : ℕ → ℂ,
    ComplexSeriesConverges a → ComplexSequenceConverges a 0

def complexAbsoluteConvergence : Prop :=
  ∀ a : ℕ → ℂ,
    ComplexSeriesAbsolutelyConverges a → ComplexSeriesConverges a

def complexAbsoluteRemainder : Prop :=
  ∀ a : ℕ → ℂ,
    ∀ S : ℂ, ComplexSeriesAbsolutelyConverges a → ComplexSeriesHasSum a S →
      ∀ N : ℕ, ∃ A : ℝ, RealSeriesHasSum (fun n => ‖a (n + N)‖) A ∧
        ‖S - complexPrefixValue a N‖ ≤ A

end Specs.FourVolumes.AN01
