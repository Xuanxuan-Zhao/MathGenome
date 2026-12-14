import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LSeries.Basic

open scoped BigOperators
open Filter

namespace LocalUniformity

noncomputable section

def modelLog (X : ℝ) : ℝ := Real.log X

def modelLogLog (X : ℝ) : ℝ := Real.log (modelLog X)

def modelCutoff (X : ℝ) : ℝ := Real.exp (modelLogLog X ^ 2)

def modelHeight (X : ℝ) : ℝ := Real.rpow X (modelLogLog X)

def modelLower (X : ℝ) : ℝ := X * Real.exp (-(modelLogLog X ^ 5))

def modelUpper (X : ℝ) : ℝ := X * Real.exp (modelLogLog X ^ 5)

def modelUpperLog (X : ℝ) : ℝ := Real.log (modelUpper X)

def modelDivisorCutoff (X : ℝ) : ℝ := Real.exp (modelLogLog X ^ 4)

def roughDensity (R : ℝ) : ℝ :=
  ∏ p ∈ primesUpTo R, (1 - 1 / (p : ℝ))

def smoothNumbers (R : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ R}

def roughNumbers (R : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∀ p ∈ n.primeFactors, R < (p : ℝ)}

/-- Apply this with `R = modelCutoff X` for the squared distance in the model. -/
def roughDistanceSq (X R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) : ℝ :=
  ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => R < (p : ℝ)),
    (1 - (b p * conjugate (characterSequence ψ p) * archimedeanTwist (-v) p).re) / (p : ℝ)

def roughCoefficients (R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) : ArithmeticSequence := by
  classical
  exact fun n => if n ∈ roughNumbers R then b n * conjugate (characterSequence ψ n) else 0

/-- The rough Dirichlet series, used on `1 < s.re`. -/
def roughDirichletSeries (R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LSeries (roughCoefficients R b ψ) s

/-- The normalized completely multiplicative extension of the values of `f` at primes. -/
def completeExtension (f : ArithmeticSequence) : ArithmeticSequence :=
  fun n => ∏ p ∈ n.primeFactors, f p ^ n.factorization p

/-- The multiplicative model associated to a cutoff, a character and a frequency. -/
def modelSequence (R : ℝ) (f : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (τ : ℝ) : ArithmeticSequence :=
  fun n => ∏ p ∈ n.primeFactors,
    if (p : ℝ) ≤ R then f (p ^ n.factorization p)
    else characterTwist ξ τ p ^ n.factorization p

def completeModel (R : ℝ) (f : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (τ : ℝ) : ArithmeticSequence :=
  completeExtension (modelSequence R f ξ τ)

namespace ModelDataSpec

def realScaleType := ℝ → ℝ

def numberSetType := ℝ → Set ℕ

def roughDistanceSqType :=
  ℝ → ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℝ

def roughCoefficientsType :=
  ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ArithmeticSequence

def roughDirichletSeriesType :=
  ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℂ → ℂ

def completeExtensionType := ArithmeticSequence → ArithmeticSequence

def modelSequenceType :=
  ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q],
    DirichletCharacter ℂ q → ℝ → ArithmeticSequence

def cutoffEventuallyGtStatement : Prop :=
  ∀ A : ℝ, ∀ᶠ X : ℝ in atTop, Real.rpow (modelLog X) A < modelCutoff X

def oneSmoothStatement : Prop := ∀ R : ℝ, 1 ∈ smoothNumbers R

def oneRoughStatement : Prop := ∀ R : ℝ, 1 ∈ roughNumbers R

def roughSummableStatement : Prop :=
  ∀ (R : ℝ) (b : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (s : ℂ),
    OneBounded b → 1 < s.re → LSeriesSummable (roughCoefficients R b ψ) s

def completeExtensionOneStatement : Prop :=
  ∀ f : ArithmeticSequence, completeExtension f 1 = 1

def completeExtensionMultiplicativeStatement : Prop :=
  ∀ f : ArithmeticSequence, CompletelyMultiplicative (completeExtension f)

def completeExtensionPrimeStatement : Prop :=
  ∀ (f : ArithmeticSequence) (p : ℕ), p.Prime → completeExtension f p = f p

def completeExtensionOneBoundedStatement : Prop :=
  ∀ f : ArithmeticSequence, OneBounded f → OneBounded (completeExtension f)

def modelOneStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ), modelSequence R f ξ τ 1 = 1

def modelMultiplicativeStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ), CoprimeMultiplicative (modelSequence R f ξ τ)

def modelPrimePowStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (p a : ℕ), p.Prime → 0 < a →
    modelSequence R f ξ τ (p ^ a) =
      if (p : ℝ) ≤ R then f (p ^ a) else characterTwist ξ τ p ^ a

def modelOneBoundedStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ),
    OneBounded f → OneBounded (modelSequence R f ξ τ)

def completeModelOneStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ), completeModel R f ξ τ 1 = 1

def completeModelMultiplicativeStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ), CompletelyMultiplicative (completeModel R f ξ τ)

def completeModelPrimePowStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (p a : ℕ), p.Prime →
    completeModel R f ξ τ (p ^ a) = modelSequence R f ξ τ p ^ a

def completeModelOneBoundedStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ),
    OneBounded f → OneBounded (completeModel R f ξ τ)

def smallPrimeAgreementStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (p : ℕ), p.Prime → (p : ℝ) ≤ R →
    completeExtension f p = f p ∧ modelSequence R f ξ τ p = f p ∧
      completeModel R f ξ τ p = f p

end ModelDataSpec

end
end LocalUniformity
