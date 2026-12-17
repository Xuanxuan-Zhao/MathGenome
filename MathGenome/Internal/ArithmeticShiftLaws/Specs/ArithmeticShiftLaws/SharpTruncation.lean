import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import Mathlib.Analysis.Complex.Exponential

namespace ArithmeticShiftLaws.SharpTruncationSpec

open CoreSpec TailCriteriaSpec ScaleReadingsSpec

noncomputable section

/-- Signed truncation in probability for every fixed completely multiplicative phase. -/
def FixedPhaseTruncation (J : ℕ → ℂ) : Prop :=
  ∀ f : Phase, IsCompletelyMultiplicative f →
    TailNegligible id J (fun _ n => (f n : ℂ))

/-- The difference between the full and truncated readings on the same gated sample.
Both readings use the same default at nonpositive arguments. -/
def affineTruncationError (default : ℂ) (a c d : ℕ+) (b : ℤ)
    (J f : ℕ → ℂ) (D n : ℕ) : ℂ :=
  signedScaleReading default c d (dirichletConvolution J f) ((a : ℤ) * n + b) -
    signedScaleReading default c d (truncatedConvolution J f D) ((a : ℤ) * n + b)

/-- One event on the common sample controls all bounded inputs at any fixed finite
family of affine readings, with arbitrary integer intercepts and positive scales. -/
def UniformAffineTruncation (J : ℕ → ℂ) : Prop :=
  ∀ (k : ℕ) (a c d : Fin k → ℕ+) (b : Fin k → ℤ) (default : Fin k → ℂ),
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ N : ℕ, 0 < N →
        prefixEventProbability N
          {n | ∃ i : Fin k, ∃ f : ℕ → ℂ, (∀ m : ℕ, 0 < m → ‖f m‖ ≤ 1) ∧
            ε < ‖affineTruncationError (default i) (a i) (c i) (d i) (b i) J f D n‖} < δ

def sharpTruncationStatement : Prop :=
  ∀ J : ℕ → ℂ, IsMultiplicative J →
    (PrimeTailCriterion J ↔ AbsoluteTailNegligible id J) ∧
      (AbsoluteTailNegligible id J ↔ FixedPhaseTruncation J)

def sharpUniformAffineTruncationStatement : Prop :=
  ∀ J : ℕ → ℂ, IsMultiplicative J → (PrimeTailCriterion J ↔ UniformAffineTruncation J)

def primeSquareExampleStatement : Prop :=
  ∃ J : ℕ → ℂ, IsMultiplicative J ∧
    (∀ p : ℕ, p.Prime → J p = 0) ∧
    (∀ p k : ℕ, p.Prime → 2 ≤ k → J (p ^ k) = (Real.exp ((p ^ k : ℕ) : ℝ) : ℂ)) ∧
    ¬ Summable (fun p : Nat.Primes => ‖J ((p : ℕ) ^ 2)‖ / ((p : ℝ) ^ 2)) ∧
    ¬ Summable (fun d : ℕ => ‖J d‖ / (d : ℝ)) ∧
    PrimeTailCriterion J ∧ UniformAffineTruncation J

end

end ArithmeticShiftLaws.SharpTruncationSpec
