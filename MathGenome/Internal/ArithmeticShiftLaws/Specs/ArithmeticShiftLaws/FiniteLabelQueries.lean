import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.StableSpan
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalLabels
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Algebra.Algebra.Prod

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.FiniteLabelQueriesSpec

open CoreSpec StableSpanSpec LocalLabelsSpec

noncomputable section

def constantMap : ℕ → ℂ × ℂ := fun _ => (1, 1)

def supportedMap (P : Finset ℕ) (n : ℕ) : ℂ × ℂ := by
  classical
  exact (1, if SupportedOnPrimes n P then 1 else 0)

def avoidsPrimeMap (q n : ℕ) : ℂ × ℂ :=
  (1, if q ∣ n then 0 else 1)

def diagonal : Subalgebra ℂ (ℂ × ℂ) := (Algebra.ofId ℂ (ℂ × ℂ)).range

def agrees (P : Finset ℕ) (V W : ℕ → ℂ × ℂ) : Prop :=
  ∀ p ∈ P, ∀ k : ℕ, 0 < k → V (p ^ k) = W (p ^ k)

def observeSecond : (ℂ × ℂ) →ₗ[ℂ] ℂ := (AlgHom.snd ℂ ℂ ℂ).toLinearMap

def oneSiteLaw (V : ℕ → ℂ × ℂ) (N : ℕ) (hN : 0 < N) : ProbabilityMeasure ℂ :=
  (uniformPrefix N hN).map (fun n => observeSecond (V n))

def pointLaw (c : ℂ) : ProbabilityMeasure ℂ :=
  ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩

def stableSpans : Prop :=
  IsCompletelyMultiplicative constantMap ∧
    ∀ P : Finset ℕ, IsPrimeSet P →
      IsCompletelyMultiplicative (supportedMap P) ∧ agrees P constantMap (supportedMap P) ∧
      ∀ Q : Finset ℕ, IsPrimeSet Q →
        IsStablePrimeSet constantMap Q ∧ IsStablePrimeSet (supportedMap P) Q ∧
        primeAvoidingSpan constantMap Q = diagonal.toSubmodule ∧
        primeAvoidingSpan (supportedMap P) Q = ⊤ ∧
        diagonal.toSubmodule ≠ ⊤

def falseCertificate : Prop :=
  ∀ P Q : Finset ℕ, IsPrimeSet P → IsPrimeSet Q →
    ∃ q : ℕ, q.Prime ∧ q ∉ P ∪ Q ∧
      IsCompletelyMultiplicative (avoidsPrimeMap q) ∧
      agrees P constantMap (avoidsPrimeMap q) ∧
      primeAvoidingSpan (avoidsPrimeMap q) Q = ⊤ ∧
      primeAvoidingSpan (avoidsPrimeMap q) (insert q Q) = diagonal.toSubmodule ∧
      ¬ IsStablePrimeSet (avoidsPrimeMap q) Q

def scalarTails : Prop :=
  (∀ χ : diagonal →ₐ[ℂ] ℂ, χ = (AlgHom.snd ℂ ℂ ℂ).comp diagonal.val) ∧
  ∀ P : Finset ℕ, IsPrimeSet P →
    EqOnPositive (primeReducedMap constantMap P) constantMap ∧
    EqOnPositive (primeReducedMap (supportedMap P) P) (supportedMap P) ∧
    (∀ p : ℕ, p.Prime → observeSecond (constantMap p) ≠ 0) ∧
    (∀ p : ℕ, p.Prime → (observeSecond (supportedMap P p) = 0 ↔ p ∉ P)) ∧
    Summable (zeroPrimeWeight (AlgHom.id ℂ ℂ) (fun n => observeSecond (constantMap n))) ∧
    ¬ Summable (zeroPrimeWeight (AlgHom.id ℂ ℂ) (fun n => observeSecond (supportedMap P n)))

def limitingLaws : Prop :=
  pointLaw 1 ≠ pointLaw 0 ∧
  ∀ P : Finset ℕ, IsPrimeSet P →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N),
      IsTightMeasureSet (Set.range (fun j => (oneSiteLaw constantMap (N j) (hN.1 j) : Measure ℂ))) ∧
      IsTightMeasureSet (Set.range (fun j => (oneSiteLaw (supportedMap P) (N j) (hN.1 j) : Measure ℂ))) ∧
      Tendsto (fun j => oneSiteLaw constantMap (N j) (hN.1 j)) atTop (𝓝 (pointLaw 1)) ∧
      Tendsto (fun j => oneSiteLaw (supportedMap P) (N j) (hN.1 j)) atTop (𝓝 (pointLaw 0))

/-- The next positive prime-power query is a function of the answers already seen. -/
def queryAnswers (choose : List (ℂ × ℂ) → Nat.Primes × ℕ+)
    (V : ℕ → ℂ × ℂ) : ℕ → List (ℂ × ℂ)
  | 0 => []
  | k + 1 =>
    let previous := queryAnswers choose V k
    let next := choose previous
    previous ++ [V ((next.1 : ℕ) ^ (next.2 : ℕ))]

abbrev constantMapType := type_of% @constantMap
abbrev supportedMapType := type_of% @supportedMap
abbrev avoidsPrimeMapType := type_of% @avoidsPrimeMap
abbrev diagonalType := type_of% @diagonal
abbrev observeSecondType := type_of% @observeSecond
abbrev oneSiteLawType := type_of% @oneSiteLaw
abbrev queryAnswersType := type_of% @queryAnswers

def adaptiveQueries : Prop :=
  ∀ (choose : List (ℂ × ℂ) → Nat.Primes × ℕ+) (k : ℕ)
    (Q : Finset ℕ), IsPrimeSet Q →
    ∃ (P : Finset ℕ) (q : ℕ), IsPrimeSet P ∧ q.Prime ∧ q ∉ P ∪ Q ∧
      (∀ j ≤ k, queryAnswers choose (supportedMap P) j = queryAnswers choose constantMap j ∧
        queryAnswers choose (avoidsPrimeMap q) j = queryAnswers choose constantMap j) ∧
      ¬ IsStablePrimeSet (avoidsPrimeMap q) Q

end

end ArithmeticShiftLaws.FiniteLabelQueriesSpec
