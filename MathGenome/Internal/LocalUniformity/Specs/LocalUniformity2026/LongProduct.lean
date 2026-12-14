import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Tail
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Chars

open Filter
open scoped BigOperators

namespace LocalUniformity.LongProductSpec

noncomputable section

/-- The induced twist of the multiplicative model. -/
def twistedModel (R : ℝ) (f : ArithmeticSequence) {q Q : ℕ} [NeZero q] [NeZero Q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (h : q ∣ Q) : ArithmeticSequence :=
  fun n => modelSequence R f ξ τ n *
    conjugate (characterSequence (DirichletCharacter.changeLevel h ξ) n) *
    archimedeanTwist (-τ) n

def twistedModelType :=
  ℝ → ArithmeticSequence → ∀ {q Q : ℕ} [NeZero q] [NeZero Q],
    DirichletCharacter ℂ q → ℝ → q ∣ Q → ArithmeticSequence

def eulerFactor (a : ArithmeticSequence) (p : ℕ) : ℂ :=
  (1 - (p : ℂ)⁻¹) * ∑' b : ℕ, a (p ^ b) * ((p : ℂ)⁻¹) ^ b

def eulerFactorType := ArithmeticSequence → ℕ → ℂ

def dyadicMean (a : ArithmeticSequence) (X : ℝ) : ℂ :=
  (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, a n) / (X : ℂ)

def dyadicMeanType := ArithmeticSequence → ℝ → ℂ

def admissibleLevel (f : ArithmeticSequence) (q Q : ℕ) : Prop :=
  Q = Nat.lcm 2 q ∨ (Q = q ∧ CompletelyMultiplicative f)

def HasDivisorCoefficients (R : ℝ) (a : ArithmeticSequence) : Prop :=
  ∃ u : ArithmeticSequence, u 1 = 1 ∧ CoprimeMultiplicative u ∧
    (∀ n, n ∉ smoothNumbers R → u n = 0) ∧
    (∀ n, ‖u n‖ ≤ (2 : ℝ) ^ n.primeFactors.card) ∧
    (∀ p b, p.Prime → u (p ^ (b + 1)) = a (p ^ (b + 1)) - a (p ^ b)) ∧
    (∀ n, 0 < n → a n = ∑ d ∈ n.divisors, u d)

def divisorCoefficientsStatement : Prop :=
  ∀ (R : ℝ) (a : ArithmeticSequence), a 1 = 1 → CoprimeMultiplicative a →
    OneBounded a → (∀ p b : ℕ, p.Prime → R < (p : ℝ) → a (p ^ b) = 1) →
    HasDivisorCoefficients R a

def modelDivisorCoefficientsStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q)
      (τ : ℝ) (h : q ∣ Q), (Q : ℝ) ≤ R →
      HasDivisorCoefficients R (twistedModel R f ξ τ h)

def modelMeanStatement : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q) (_ : ξ.IsPrimitive)
      (τ : ℝ) (h : q ∣ Q), q ≤ B → admissibleLevel f q Q →
      let a := twistedModel (modelCutoff X) f ξ τ h
      ‖dyadicMean a X - ∏ p ∈ primesUpTo (modelCutoff X), eulerFactor a p‖ ≤ ε

def oddFactorStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q)
      (τ : ℝ) (h : q ∣ Q) (p : ℕ), p.Prime → (p : ℝ) ≤ R → 3 ≤ p → ¬ p ∣ Q →
      let E := eulerFactor (twistedModel R f ξ τ h) p
      0 < ‖E‖ ∧
        |Real.log ‖E‖ + (1 - (f p * conjugate (characterTwist ξ τ p)).re) / (p : ℝ)| ≤
          C / (p : ℝ) ^ 2

def levelFactorStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence)
    {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q)
    (τ : ℝ) (h : q ∣ Q) (p : ℕ), p.Prime → p ∣ Q →
      eulerFactor (twistedModel R f ξ τ h) p = 1 - (p : ℂ)⁻¹

def twoFactorStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f → CompletelyMultiplicative f →
    ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (τ : ℝ), 2 ≤ R →
      let a := twistedModel R f ξ τ (dvd_refl q)
      eulerFactor a 2 = (1 - (2 : ℂ)⁻¹) / (1 - a 2 / 2) ∧
        1 / 3 ≤ ‖eulerFactor a 2‖

def productLowerStatement : Prop :=
  ∀ (B : ℕ) (D : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q) (_ : ξ.IsPrimitive)
      (τ : ℝ) (h : q ∣ Q), q ≤ B → admissibleLevel f q Q →
      pretentiousDistanceSq f (characterTwist ξ τ) X ≤ D →
      c ≤ ‖∏ p ∈ primesUpTo (modelCutoff X), eulerFactor (twistedModel (modelCutoff X) f ξ τ h) p‖

end
end LocalUniformity.LongProductSpec
