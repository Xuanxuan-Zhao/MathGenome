import Mathlib.Data.ENat.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase

open Filter MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.CoreSpec

noncomputable section

/-- Equality of arithmetic functions on the paper's domain of positive integers. -/
def EqOnPositive {E : Type*} (f g : ℕ → E) : Prop :=
  ∀ n : ℕ, 0 < n → f n = g n

/-- Use the prescribed default at every nonpositive signed argument. -/
def signedExtension {E : Type*} (default : E) (f : ℕ → E) (z : ℤ) : E :=
  if 0 < z then f z.toNat else default

/-- A sequence of positive cutoffs, indexed by row, tending to infinity. -/
def IsCutoffSequence (N : ℕ → ℕ) : Prop :=
  (∀ j, 0 < N j) ∧ Tendsto N atTop atTop

/-- The common sampling law for all observations made at one cutoff. -/
def uniformPrefix (N : ℕ) (hN : 0 < N) : ProbabilityMeasure ℕ :=
  ShiftLimits.ProcessSpec.uniformPrefix ⟨N, hN⟩

/-- The ordinary normalized sum on a finite set, used on nonempty sets. -/
def finiteAverage {ι K : Type*} [DivisionSemiring K] (S : Finset ι) (f : ι → K) : K :=
  (∑ n ∈ S, f n) / (S.card : K)

/-- The ordinary average on the positive prefix through the cutoff. -/
def prefixAverage {K : Type*} [DivisionSemiring K] (N : ℕ) (f : ℕ → K) : K :=
  (∑ n ∈ Finset.Icc 1 N, f n) / (N : K)

def prefixAverage_eq_integralStatement : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ),
    prefixAverage N f = ∫ n, f n ∂(uniformPrefix N hN : Measure ℕ)

/-- Unital multiplicativity on positive, coprime arguments. -/
def IsMultiplicative {E : Type*} [MulOneClass E] (f : ℕ → E) : Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n

/-- Unital multiplicativity on all positive arguments. -/
def IsCompletelyMultiplicative {E : Type*} [MulOneClass E] (f : ℕ → E) : Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n

/-- Additivity on positive, coprime arguments. -/
def IsAdditive {E : Type*} [Add E] (f : ℕ → E) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m + f n

def additive_oneStatement : Prop :=
  ∀ {E : Type*} [AddGroup E] (f : ℕ → E), IsAdditive f → f 1 = 0

/-- Circle-valued arithmetic functions. Multiplicativity is a separate condition. -/
abbrev Phase := ℕ → Circle

/-- The upstream bundled completely multiplicative phases, with value one at zero. -/
abbrev CompletePhase := ShiftLimits.Phase

def completePhase_iffStatement : Prop :=
  ∀ f : Phase, IsCompletelyMultiplicative f ↔
    ∃ g : CompletePhase, EqOnPositive f (fun n => g n)

/-- Linear observation of a fixed map into a complex algebra. -/
def observe {A E : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommMonoid E] [Module ℂ E] (V : ℕ → A) (L : A →ₗ[ℂ] E) : ℕ → E :=
  fun n => L (V n)

/-- The data of a scalar observation agree with the represented function on positives. -/
def IsRepresentation {A : Type} [CommRing A] [Algebra ℂ A]
    (F : ℕ → ℂ) (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) : Prop :=
  IsMultiplicative V ∧ EqOnPositive F (observe V L)

def HasRepresentationOfDimension (F : ℕ → ℂ) (k : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A),
    Module.finrank ℂ A = k ∧ ∃ (V : ℕ → A) (L : A →ₗ[ℂ] ℂ), IsRepresentation F V L

/-- The class of scalar observations of fixed finite-dimensional multiplicative maps. -/
def InScalarClass (F : ℕ → ℂ) : Prop :=
  ∃ k : ℕ, HasRepresentationOfDimension F k

/-- Dirichlet convolution, using the divisors of the positive argument. -/
def dirichletConvolution {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ d ∈ n.divisors, f d * g (n / d)

/-- The arithmetic point mass at d. -/
def pointMass {R : Type*} [Zero R] [One R] (d n : ℕ) : R :=
  if n = d then 1 else 0

/-- The arithmetic function identically one. -/
def constantOne {R : Type*} [One R] : ℕ → R := fun _ => 1

/-- The complex-valued Möbius function. -/
def moebius (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)

/-- A finite set of primes, represented by a finite set of natural numbers. -/
def IsPrimeSet (Q : Finset ℕ) : Prop :=
  ∀ p ∈ Q, Nat.Prime p

/-- No member of Q divides n. -/
def Avoids (n : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ p ∈ Q, ¬ p ∣ n

/-- Every prime divisor of n belongs to Q. -/
def SupportedOnPrimes (n : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ∈ Q

/-- The exponent of p in the prime factorization of the positive integer n. -/
def primeExponent (p n : ℕ) : ℕ := n.factorization p

/-- The part of n supported on Q. -/
def primePart (Q : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ Q, p ^ primeExponent p n

/-- Admissibility is cross coprimality of the two lists of positive integers. -/
def Admissible {m n : ℕ} (a : Fin m → ℕ+) (b : Fin n → ℕ+) : Prop :=
  ∀ i j, Nat.Coprime (a i : ℕ) (b j : ℕ)

def rectangleMatrix {m n : ℕ} (F : ℕ → ℂ) (a : Fin m → ℕ+) (b : Fin n → ℕ+) :
    Matrix (Fin m) (Fin n) ℂ :=
  fun i j => F ((a i : ℕ) * (b j : ℕ))

/-- Supremum of ranks of admissible rectangles whose columns avoid Q. -/
def restrictedCoprimeRank (F : ℕ → ℂ) (Q : Finset ℕ) : ℕ∞ :=
  ⨆ (m : ℕ) (n : ℕ) (a : Fin m → ℕ+) (b : Fin n → ℕ+)
    (_ : Admissible a b ∧ ∀ j, Avoids (b j : ℕ) Q),
    ((rectangleMatrix F a b).rank : ℕ∞)

def coprimeRank (F : ℕ → ℂ) : ℕ∞ :=
  restrictedCoprimeRank F ∅

/-- Infimum of the column-restricted ranks over finite prime sets. -/
def tailRank (F : ℕ → ℂ) : ℕ∞ :=
  ⨅ (Q : Finset ℕ) (_ : IsPrimeSet Q), restrictedCoprimeRank F Q

/-- Infimum of positive representing dimensions, with the empty infimum equal to infinity. -/
def minimumDimension (F : ℕ → ℂ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : 0 < k ∧ HasRepresentationOfDimension F k), (k : ℕ∞)

abbrev EqOnPositiveType := type_of% @EqOnPositive
abbrev signedExtensionType := type_of% @signedExtension
abbrev IsCutoffSequenceType := type_of% @IsCutoffSequence
abbrev uniformPrefixType := type_of% @uniformPrefix
abbrev finiteAverageType := type_of% @finiteAverage
abbrev prefixAverageType := type_of% @prefixAverage
abbrev IsMultiplicativeType := type_of% @IsMultiplicative
abbrev IsCompletelyMultiplicativeType := type_of% @IsCompletelyMultiplicative
abbrev IsAdditiveType := type_of% @IsAdditive
abbrev PhaseType := type_of% @Phase
abbrev CompletePhaseType := type_of% @CompletePhase
abbrev observeType := type_of% @observe
abbrev IsRepresentationType := type_of% @IsRepresentation
abbrev HasRepresentationOfDimensionType := type_of% @HasRepresentationOfDimension
abbrev InScalarClassType := type_of% @InScalarClass
abbrev dirichletConvolutionType := type_of% @dirichletConvolution
abbrev pointMassType := type_of% @pointMass
abbrev constantOneType := type_of% @constantOne
abbrev moebiusType := type_of% @moebius
abbrev IsPrimeSetType := type_of% @IsPrimeSet
abbrev AvoidsType := type_of% @Avoids
abbrev SupportedOnPrimesType := type_of% @SupportedOnPrimes
abbrev primeExponentType := type_of% @primeExponent
abbrev primePartType := type_of% @primePart
abbrev AdmissibleType := type_of% @Admissible
abbrev rectangleMatrixType := type_of% @rectangleMatrix
abbrev restrictedCoprimeRankType := type_of% @restrictedCoprimeRank
abbrev coprimeRankType := type_of% @coprimeRank
abbrev tailRankType := type_of% @tailRank
abbrev minimumDimensionType := type_of% @minimumDimension

end
end ArithmeticShiftLaws.CoreSpec
