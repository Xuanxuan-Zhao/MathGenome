import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ParityExample

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Analytic.ParitySpec

noncomputable section

def paritySignType := OrdinaryV89.ArithmeticSequence

def paritySign : paritySignType := fun n => (-1 : ℂ) ^ (n + 1)

/-- The positive integers sampled on `(x, x + H]` when both parameters are nonnegative. -/
abbrev samples := LocalUniformity.ParityExampleSpec.samples

def dyadicTwistType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℝ → ℂ

def dyadicTwist : dyadicTwistType := fun χ X τ =>
  (∑ n ∈ samples X X, paritySign n * star (OrdinaryV89.characterSequence χ n) *
    LocalUniformity.archimedeanTwist (-τ) n) / (X : ℂ)

def multiplicativeStatement : Prop :=
  OrdinaryV89.OneBounded paritySign ∧ OrdinaryV89.Multiplicative paritySign ∧
    ¬ OrdinaryV89.CompletelyMultiplicative paritySign

def eulerFactorStatement : Prop :=
  Summable (fun r : ℕ => paritySign (2 ^ r) / (2 : ℂ) ^ r) ∧
    (1 - 1 / (2 : ℂ)) * (∑' r : ℕ, paritySign (2 ^ r) / (2 : ℂ) ^ r) = 0

def linearCorrelationStatement : Prop :=
  (∀ n : ℕ, 0 < n → paritySign n * LocalUniformity.additivePhase ((n : ℝ) / 2) = -1) ∧
    ∀ x H : ℝ, 0 ≤ x → 0 ≤ H →
      ‖∑ n ∈ samples x H, paritySign n * LocalUniformity.additivePhase ((n : ℝ) / 2)‖ =
        ((samples x H).card : ℝ)

def linearBiasStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ X : ℝ, 0 < X →
    1 - 1 / X ≤ LocalUniformity.CircleSpec.polynomialCorrelation j paritySign X X

/-- Corollary 6.4(iv) restricted to primitive characters on the diagonal `H = X`. -/
def primitiveVanishingStatement : Prop :=
  ∀ (Q : ℕ) (C : ℝ), 1 ≤ Q → 1 ≤ C → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
        χ.IsPrimitive → χ.conductor ≤ Q → |τ| ≤ C → ‖dyadicTwist χ X τ‖ < ε

def principalDetectionStatement : Prop :=
  ¬ (1 : DirichletCharacter ℂ 2).IsPrimitive ∧
    Tendsto (fun X : ℝ => dyadicTwist (1 : DirichletCharacter ℂ 2) X 0)
      atTop (𝓝 (1 / 2 : ℂ))

/-- Failure of the unrestricted twist test already at `Q = 2` and `C = 1`. -/
def allTwistsFailStatement : Prop :=
  ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
      q ≤ 2 → |τ| ≤ 1 → ‖dyadicTwist χ X τ‖ < ε)

/-- With `H = X`, the primitive twist condition holds while the polynomial criterion fails. -/
def primitiveRestrictionFailsStatement : Prop :=
  primitiveVanishingStatement ∧
    ∀ j : ℕ, 2 ≤ j →
      ¬ Tendsto (fun X : ℝ => LocalUniformity.CircleSpec.polynomialCorrelation j paritySign X X)
        atTop (𝓝 0)

end

end ShiftLimits.Analytic.ParitySpec
