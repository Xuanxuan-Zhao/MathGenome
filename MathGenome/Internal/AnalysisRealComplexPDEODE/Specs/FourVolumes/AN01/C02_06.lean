import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def alternatingTailBound : Prop :=
  ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n) → Antitone b → RealSequenceConverges b 0 →
    ∃ S : ℝ, RealSeriesHasSum (fun n => (-1 : ℝ)^n * b n) S ∧
      ∀ N : ℕ, |S - realPrefixValue (fun n => (-1 : ℝ)^n * b n) N| ≤ b N

def realAbsoluteRearrangement : Prop :=
  ∀ a : ℕ → ℝ, RealSeriesAbsolutelyConverges a →
    ∃ S : ℝ, RealSeriesHasSum a S ∧ ∀ π : Equiv.Perm ℕ,
      RealSeriesAbsolutelyConverges (a ∘ π) ∧ RealSeriesHasSum (a ∘ π) S

def complexAbsoluteRearrangement : Prop :=
  ∀ a : ℕ → ℂ, ComplexSeriesAbsolutelyConverges a →
    ∃ S : ℂ, ComplexSeriesHasSum a S ∧ ∀ π : Equiv.Perm ℕ,
      ComplexSeriesAbsolutelyConverges (a ∘ π) ∧ ComplexSeriesHasSum (a ∘ π) S

def conditionalRearrangement : Prop :=
  ∀ a : ℕ → ℝ, RealSeriesConditionallyConverges a →
    ∀ L : ℝ, ∃ π : Equiv.Perm ℕ, RealSeriesHasSum (a ∘ π) L

end Specs.FourVolumes.AN01
