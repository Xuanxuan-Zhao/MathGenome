import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BitData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountingFunctions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

open scoped BigOperators

namespace ArithmeticShiftLaws.CountRowsSpec

noncomputable section

/-- The sum of reciprocal primes at most the cutoff, denoted by `B_N`. -/
def countPrimeReciprocalSum (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p

/-- The row `Y_N` from §20, with value zero when the reciprocal sum vanishes. -/
def centeredOmega (N n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ((CountingFunctionsSpec.omega n : ℝ) - countPrimeReciprocalSum N) /
      Real.sqrt (countPrimeReciprocalSum N)

/-- The sign row for convolution, with sign one at a zero of the centered count. -/
def omegaSign (N n : ℕ) : ℝ :=
  if centeredOmega N n < 0 then -1 else 1

/-- The even-site sign observation. The Boolean chooses the positive sign at a zero
of the centered count when true and the negative sign when false. -/
def parityMaskedOmegaSign (positiveAtZero : Bool) (N n : ℕ) : ℝ :=
  if 2 ∣ n then
    if centeredOmega N n = 0 ∧ positiveAtZero = false then -1 else omegaSign N n
  else 0

/-- Primes in `(x_N, x_N^(exp θ)]`. The limiting assertions use `θ > 0`. -/
def poissonPrimeBand (θ : ℝ) (N : ℕ) : Finset ℕ :=
  BitDataSpec.primeBand (BitDataSpec.bitBase N)
    (Real.rpow (BitDataSpec.bitBase N) (Real.exp θ))

/-- The number of distinct primes in the moving band that divide the argument. -/
def poissonPrimeCount (θ : ℝ) (N n : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ p ∈ poissonPrimeBand θ N, if p ∣ n then 1 else 0

/-- The divisor count `τ`. -/
def divisorCount (n : ℕ) : ℕ := n.divisors.card

/-- The divisor sum `σ`. -/
def divisorSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- Euler's totient `φ`. -/
def eulerTotient : ℕ → ℕ := Nat.totient

/-- The Liouville phase `λ`, with circle-valued default one at zero. -/
def liouvillePhase : CoreSpec.Phase :=
  fun n => (-1 : Circle) ^ CountingFunctionsSpec.bigOmega n

def liouvillePhase_eq_liouvilleStatement : Prop :=
  ∀ n : ℕ, 0 < n → (liouvillePhase n : ℂ) = (ArithmeticFunction.liouville n : ℂ)

def liouvillePhase_completelyMultiplicativeStatement : Prop :=
  CoreSpec.IsCompletelyMultiplicative liouvillePhase

abbrev countPrimeReciprocalSumType := type_of% @countPrimeReciprocalSum
abbrev centeredOmegaType := type_of% @centeredOmega
abbrev omegaSignType := type_of% @omegaSign
abbrev parityMaskedOmegaSignType := type_of% @parityMaskedOmegaSign
abbrev poissonPrimeBandType := type_of% @poissonPrimeBand
abbrev poissonPrimeCountType := type_of% @poissonPrimeCount
abbrev divisorCountType := type_of% @divisorCount
abbrev divisorSumType := type_of% @divisorSum
abbrev eulerTotientType := type_of% @eulerTotient
abbrev liouvillePhaseType := type_of% @liouvillePhase

end

end ArithmeticShiftLaws.CountRowsSpec
