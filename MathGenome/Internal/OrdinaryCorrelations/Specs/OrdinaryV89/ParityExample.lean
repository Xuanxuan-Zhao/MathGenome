import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ParityExample
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Circle

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.ParityExampleSpec

noncomputable section

def paritySignType := ArithmeticSequence

/-- The example in the proof of Corollary 1.13. The value at zero is auxiliary. -/
def paritySign : ArithmeticSequence := fun n => (-1 : ℂ) ^ (n + 1)

/-- At nonnegative endpoints, the samples are the integers in `(x, x + H]`. -/
abbrev samples := LocalUniformity.ParityExampleSpec.samples

def dyadicTwistType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℝ → ℂ

/-- The character twist on `(X, 2X]`, normalized by the real length `H = X`. -/
def dyadicTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X τ : ℝ) : ℂ :=
  (∑ n ∈ samples X X,
    paritySign n * star (characterSequence χ n) * LocalUniformity.archimedeanTwist (-τ) n) /
      (X : ℂ)

def multiplicativeStatement : Prop :=
  OneBounded paritySign ∧ Multiplicative paritySign ∧ ¬ CompletelyMultiplicative paritySign

/-- The phase with polynomial `t ↦ t / 2` gives full correlation on every interval. -/
def linearCorrelationStatement : Prop :=
  (∀ n : ℕ, 0 < n → paritySign n * LocalUniformity.additivePhase ((n : ℝ) / 2) = -1) ∧
  ∀ x H : ℝ, 0 ≤ x → 0 ≤ H →
    ‖∑ n ∈ samples x H, paritySign n * LocalUniformity.additivePhase ((n : ℝ) / 2)‖ =
      ((samples x H).card : ℝ)

/-- The normalized polynomial test in Corollary 1.13(iii) has positive bias
at every sufficiently large real scale when `H = X`. -/
def linearBiasStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ X : ℝ, 0 < X →
    1 - 1 / X ≤ LocalUniformity.CircleSpec.polynomialCorrelation j paritySign X X

/-- Cancellation at all bounded frequencies and bounded primitive conductors,
including the character of modulus one. -/
def primitiveVanishingStatement : Prop :=
  ∀ (Q : ℕ) (C : ℝ), 1 ≤ Q → 1 ≤ C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
        χ.IsPrimitive → χ.conductor ≤ Q → |τ| ≤ C → ‖dyadicTwist χ X τ‖ < ε

def principalDetectionStatement : Prop :=
  ¬ (1 : DirichletCharacter ℂ 2).IsPrimitive ∧
    Tendsto (fun X : ℝ => dyadicTwist (1 : DirichletCharacter ℂ 2) X 0) atTop (𝓝 (1 / 2 : ℂ))

/-- Even the twist family with modulus bound two and frequency bound one fails to vanish. -/
def allTwistsFailStatement : Prop :=
  ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
      q ≤ 2 → |τ| ≤ 1 → ‖dyadicTwist χ X τ‖ < ε)

def eulerFactorStatement : Prop :=
  Summable (fun b : ℕ => paritySign (2 ^ b) / (2 : ℂ) ^ b) ∧
    (1 - 1 / (2 : ℂ)) * (∑' b : ℕ, paritySign (2 ^ b) / (2 : ℂ) ^ b) = 0

end
end OrdinaryV89.ParityExampleSpec
