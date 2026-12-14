import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators
open Filter

namespace LocalUniformity.ParityExampleSpec

noncomputable section

/-- The prime-two example, with the value at zero auxiliary. -/
def paritySign (n : ℕ) : ℂ := if Even n then -1 else 1

/-- The positive integer samples in the real interval `(x, x + H]` for `x ≥ 0`. -/
def samples (x H : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊

/-- The normalized twist on the original dyadic interval, with `H = X`. -/
def dyadicTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X τ : ℝ) : ℂ :=
  (∑ n ∈ samples X X,
      paritySign n * conjugate (characterSequence χ n) * archimedeanTwist (-τ) n) / (X : ℂ)

def multiplicativeStatement : Prop :=
  CoprimeMultiplicative paritySign ∧ OneBounded paritySign

def linearCorrelationStatement : Prop :=
  (∀ n : ℕ, 0 < n → paritySign n * additivePhase ((n : ℝ) / 2) = -1) ∧
  ∀ x H : ℝ, 0 ≤ x → 0 ≤ H →
    ‖∑ n ∈ samples x H, paritySign n * additivePhase ((n : ℝ) / 2)‖ =
      ((samples x H).card : ℝ)

def primitiveVanishingStatement : Prop :=
  ∀ (Q : ℕ) (C : ℝ), 1 ≤ Q → 1 ≤ C →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ (X : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
        X₀ ≤ X → χ.IsPrimitive → χ.conductor ≤ Q → |τ| ≤ C →
        ‖dyadicTwist χ X τ‖ < ε

def principalDetectionStatement : Prop :=
  ¬ (1 : DirichletCharacter ℂ 2).IsPrimitive ∧
    Tendsto (fun X : ℝ => dyadicTwist (1 : DirichletCharacter ℂ 2) X 0)
      atTop (nhds (1 / 2 : ℂ))

/-- The local Euler factor `(1 − 1/p) ∑_{b≥0} f(p^b)/p^b` at `p = 2`. -/
def eulerFactorStatement : Prop :=
  Summable (fun b : ℕ => paritySign (2 ^ b) / (2 : ℂ) ^ b) ∧
    (1 - 1 / (2 : ℂ)) * (∑' b : ℕ, paritySign (2 ^ b) / (2 : ℂ) ^ b) = 0

end
end LocalUniformity.ParityExampleSpec
