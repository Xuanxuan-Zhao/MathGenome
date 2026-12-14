import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace LocalUniformity.EulerSpec

open ArithmeticFunction

def rightHalfPlane : Set ℂ := {s | 1 < s.re}

noncomputable def dirichletSeries (f : ArithmeticSequence) : ℂ → ℂ :=
  LSeries f

noncomputable def primeTerm (f : ArithmeticSequence) (p : Nat.Primes) (s : ℂ) : ℂ :=
  f p * (p : ℂ) ^ (-s)

noncomputable def eulerFactor (f : ArithmeticSequence) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (1 - primeTerm f p s)⁻¹

/-- The second index represents the positive exponent (k+1). -/
noncomputable def logTerm (f : ArithmeticSequence) (i : Nat.Primes × ℕ) (s : ℂ) : ℂ :=
  primeTerm f i.1 s ^ (i.2 + 1) / ((i.2 : ℂ) + 1)

noncomputable def eulerLogarithm (f : ArithmeticSequence) (s : ℂ) : ℂ :=
  ∑' i : Nat.Primes × ℕ, logTerm f i s

noncomputable def mangoldtTwist (f : ArithmeticSequence) (n : ℕ) : ℂ :=
  f n * vonMangoldt n

def dirichletSeriesType := ArithmeticSequence → ℂ → ℂ
def eulerLogarithmType := ArithmeticSequence → ℂ → ℂ

def seriesConvergenceStatement : Prop :=
  ∀ f : ArithmeticSequence, OneBounded f →
    HasSumLocallyUniformlyOn (fun n s ↦ LSeries.term f s n)
      (dirichletSeries f) rightHalfPlane ∧
    ∀ s ∈ rightHalfPlane, Summable (fun n ↦ ‖LSeries.term f s n‖)

def productStatement : Prop :=
  ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
    HasProdLocallyUniformlyOn (eulerFactor f) (dirichletSeries f) rightHalfPlane ∧
    ∀ s ∈ rightHalfPlane, Summable (fun p ↦ ‖eulerFactor f p s - 1‖)

def logarithmStatement : Prop :=
  ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
    HasSumLocallyUniformlyOn (logTerm f) (eulerLogarithm f) rightHalfPlane ∧
    DifferentiableOn ℂ (eulerLogarithm f) rightHalfPlane ∧
    ∀ s ∈ rightHalfPlane, Summable (fun i ↦ ‖logTerm f i s‖) ∧
      Complex.exp (eulerLogarithm f s) = dirichletSeries f s

def logarithmicDerivativeStatement : Prop :=
  ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
    HasSumLocallyUniformlyOn (fun i s ↦ deriv (logTerm f i) s)
      (fun s ↦ -LSeries (mangoldtTwist f) s) rightHalfPlane ∧
    ∀ s ∈ rightHalfPlane,
      Summable (fun i ↦ ‖deriv (logTerm f i) s‖) ∧
      Summable (fun n ↦ ‖LSeries.term (mangoldtTwist f) s n‖) ∧
      HasDerivAt (eulerLogarithm f) (-LSeries (mangoldtTwist f) s) s ∧
      -deriv (dirichletSeries f) s / dirichletSeries f s = LSeries (mangoldtTwist f) s

def mangoldtDivisorStatement : Prop :=
  (∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, vonMangoldt d = Real.log n) ∧
  ∀ f : ArithmeticSequence, CompletelyMultiplicative f →
    ∀ n : ℕ, 0 < n →
      ∑ d ∈ n.divisors, mangoldtTwist f d * f (n / d) = f n * (Real.log n : ℂ)

def characterAgreementStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    χ.LFunction s = dirichletSeries (characterSequence χ) s

end LocalUniformity.EulerSpec
