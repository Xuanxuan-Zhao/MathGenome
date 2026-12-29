import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def realSummationParts : Prop :=
  ∀ (a b : ℕ → ℝ) (p q : ℕ), p ≤ q →
    (∑ n ∈ Finset.Icc p q, a n * b n) =
      realPartialSum a q * b q - realPrefixValue a p * b p +
        ∑ n ∈ Finset.Ico p q, realPartialSum a n * (b n - b (n + 1))

def realDirichlet : Prop :=
  ∀ (a : ℕ → ℝ) (b : ℕ → ℝ),
    (∃ M : ℝ, ∀ n, |realPartialSum a n| ≤ M) →
    (Monotone b ∨ Antitone b) → RealSequenceConverges b 0 →
    RealSeriesConverges (fun n => a n * b n)

def realAbel : Prop :=
  ∀ (a : ℕ → ℝ) (b : ℕ → ℝ), RealSeriesConverges a →
    (Monotone b ∨ Antitone b) → (∃ M : ℝ, ∀ n, |b n| ≤ M) →
    RealSeriesConverges (fun n => a n * b n)

def realMertens : Prop :=
  ∀ (a b : ℕ → ℝ) (A B : ℝ),
    RealSeriesAbsolutelyConverges a → RealSeriesHasSum a A →
    RealSeriesHasSum b B → RealSeriesHasSum (realCauchyProduct a b) (A * B)

def realCauchyProductAbsolute : Prop :=
  ∀ (a b : ℕ → ℝ),
    RealSeriesAbsolutelyConverges a → RealSeriesAbsolutelyConverges b →
    RealSeriesAbsolutelyConverges (realCauchyProduct a b)

def complexSummationParts : Prop :=
  ∀ (a b : ℕ → ℂ) (p q : ℕ), p ≤ q →
    (∑ n ∈ Finset.Icc p q, a n * b n) =
      complexPartialSum a q * b q - complexPrefixValue a p * b p +
        ∑ n ∈ Finset.Ico p q, complexPartialSum a n * (b n - b (n + 1))

def complexDirichlet : Prop :=
  ∀ (a : ℕ → ℂ) (b : ℕ → ℝ),
    (∃ M : ℝ, ∀ n, ‖complexPartialSum a n‖ ≤ M) →
    (Monotone b ∨ Antitone b) → RealSequenceConverges b 0 →
    ComplexSeriesConverges (fun n => a n * (b n : ℂ))

def complexAbel : Prop :=
  ∀ (a : ℕ → ℂ) (b : ℕ → ℝ), ComplexSeriesConverges a →
    (Monotone b ∨ Antitone b) → (∃ M : ℝ, ∀ n, |b n| ≤ M) →
    ComplexSeriesConverges (fun n => a n * (b n : ℂ))

def complexMertens : Prop :=
  ∀ (a b : ℕ → ℂ) (A B : ℂ),
    ComplexSeriesAbsolutelyConverges a → ComplexSeriesHasSum a A →
    ComplexSeriesHasSum b B → ComplexSeriesHasSum (complexCauchyProduct a b) (A * B)

def complexCauchyProductAbsolute : Prop :=
  ∀ (a b : ℕ → ℂ),
    ComplexSeriesAbsolutelyConverges a → ComplexSeriesAbsolutelyConverges b →
    ComplexSeriesAbsolutelyConverges (complexCauchyProduct a b)

end Specs.FourVolumes.AN01
