import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountingFunctions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree

namespace ArithmeticShiftLaws.PrimeConvolutionsSpec

open CoreSpec CountingFunctionsSpec

/-- The indicator of the primes, considered as a complex-valued arithmetic function. -/
def primeIndicator (n : ℕ) : ℂ := if n.Prime then 1 else 0

/-- The indicator of the squarefree integers with exactly `k` prime factors. -/
def squarefreePrimeCountIndicator (k n : ℕ) : ℂ :=
  if Squarefree n ∧ omega n = k then 1 else 0

/-- The pointwise binomial coefficient of the distinct-prime count. -/
def omegaBinomial (k n : ℕ) : ℂ := (omega n).choose k

abbrev primeIndicatorType := type_of% @primeIndicator
abbrev squarefreePrimeCountIndicatorType := type_of% @squarefreePrimeCountIndicator
abbrev omegaBinomialType := type_of% @omegaBinomial

def moebius_convolution_omegaStatement : Prop :=
  EqOnPositive (dirichletConvolution moebius (fun n => (omega n : ℂ))) primeIndicator

def moebius_convolution_logStatement : Prop :=
  EqOnPositive (dirichletConvolution moebius (fun n => (Real.log (n : ℝ) : ℂ)))
    (fun n => (vonMangoldt n : ℂ))

def moebius_convolution_omegaBinomialStatement : Prop :=
  ∀ k : ℕ, EqOnPositive (dirichletConvolution moebius (omegaBinomial k))
    (squarefreePrimeCountIndicator k)

def scalarClass_primeIndicatorStatement : Prop :=
  InScalarClass primeIndicator

def scalarClass_vonMangoldtStatement : Prop :=
  InScalarClass (fun n => (vonMangoldt n : ℂ))

def scalarClass_omegaBinomialStatement : Prop :=
  ∀ k : ℕ, InScalarClass (omegaBinomial k)

def scalarClass_squarefreePrimeCountIndicatorStatement : Prop :=
  ∀ k : ℕ, InScalarClass (squarefreePrimeCountIndicator k)

def scalarClass_pointMassStatement : Prop :=
  ∀ d : ℕ, 0 < d → InScalarClass (pointMass d)

end ArithmeticShiftLaws.PrimeConvolutionsSpec
