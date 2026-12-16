import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongProduct

open Filter
open scoped BigOperators

namespace ShiftLimits.Analytic.ModelTwistSpec

open OrdinaryV89 (ArithmeticSequence OneBounded Multiplicative CompletelyMultiplicative)
open LocalUniformity (characterSequence characterTwist modelCutoff pretentiousDistanceSq primesUpTo)
open LocalUniformity.LongProductSpec (twistedModel dyadicMean eulerFactor HasDivisorCoefficients)

noncomputable section

/-- The allowed inducing levels for the long twist. -/
def AllowedLevel (f : ArithmeticSequence) (q Q : ℕ) : Prop :=
  Q = Nat.lcm 2 q ∨ (Q = q ∧ CompletelyMultiplicative f)

/-- The divisor expansion of the twisted model, once the cutoff contains the level. -/
def divisorCoefficientsStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q)
      (τ : ℝ) (h : q ∣ Q), (Q : ℝ) ≤ R →
      HasDivisorCoefficients R (twistedModel R f ξ τ h)

/-- A conductor bound makes the divisor expansion available uniformly for large `X`. -/
def eventualDivisorCoefficientsStatement : Prop :=
  ∀ B : ℕ, ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q),
      ξ.IsPrimitive → ∀ (τ : ℝ) (h : q ∣ Q), q ≤ B → AllowedLevel f q Q →
        HasDivisorCoefficients (modelCutoff X) (twistedModel (modelCutoff X) f ξ τ h)

/-- The Euler product gives the dyadic mean up to an error tending uniformly to zero. -/
def modelMeanStatement : Prop :=
  ∀ (B : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q),
      ξ.IsPrimitive → ∀ (τ : ℝ) (h : q ∣ Q), q ≤ B → AllowedLevel f q Q →
      let a := twistedModel (modelCutoff X) f ξ τ h
      ‖dyadicMean a X - ∏ p ∈ primesUpTo (modelCutoff X), eulerFactor a p‖ ≤ ε

/-- The series bound and logarithmic expansion for every odd prime in the product. -/
def oddFactorStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q)
      (τ : ℝ) (h : q ∣ Q) (p : ℕ), p.Prime → (p : ℝ) ≤ R → 3 ≤ p →
      let a := twistedModel R f ξ τ h
      1 - 1 / ((p : ℝ) - 1) ≤ ‖∑' r : ℕ, a (p ^ r) * ((p : ℂ)⁻¹) ^ r‖ ∧
        0 < ‖eulerFactor a p‖ ∧
        |Real.log ‖eulerFactor a p‖ + (1 - (a p).re) / (p : ℝ)| ≤ C / (p : ℝ) ^ 2

def levelFactorStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q Q : ℕ} [NeZero q] [NeZero Q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (h : q ∣ Q) (p : ℕ), p.Prime → p ∣ Q →
      eulerFactor (twistedModel R f ξ τ h) p = 1 - (p : ℂ)⁻¹

def vanishingAtTwoStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence) {q Q : ℕ} [NeZero q] [NeZero Q]
    (ξ : DirichletCharacter ℂ q) (τ : ℝ) (h : q ∣ Q),
      characterSequence (DirichletCharacter.changeLevel h ξ) 2 = 0 →
      eulerFactor (twistedModel R f ξ τ h) 2 = (1 : ℂ) / 2

def twoFactorStatement : Prop :=
  ∀ (R : ℝ) (f : ArithmeticSequence), OneBounded f → CompletelyMultiplicative f →
    ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (τ : ℝ), 2 ≤ R →
      let a := twistedModel R f ξ τ (dvd_refl q)
      eulerFactor a 2 = (1 - (2 : ℂ)⁻¹) / (1 - a 2 / 2) ∧
        1 / 3 ≤ ‖eulerFactor a 2‖

/-- The bound on the full distance uses the original function and primitive twist. -/
def modelLowerBoundStatement : Prop :=
  ∀ (B : ℕ) (D : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence), OneBounded f → Multiplicative f →
    ∀ {q Q : ℕ} [NeZero q] [NeZero Q] (ξ : DirichletCharacter ℂ q),
      ξ.IsPrimitive → ∀ (τ : ℝ) (h : q ∣ Q), q ≤ B → AllowedLevel f q Q →
      pretentiousDistanceSq f (characterTwist ξ τ) X ≤ D →
      let a := twistedModel (modelCutoff X) f ξ τ h
      c ≤ ‖∏ p ∈ primesUpTo (modelCutoff X), eulerFactor a p‖ ∧
        c ≤ ‖dyadicMean a X‖

end
end ShiftLimits.Analytic.ModelTwistSpec
