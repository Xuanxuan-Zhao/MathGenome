import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeFactors

open scoped BigOperators
open LocalUniformity (finiteAverage ModelPair modelCutoff primesUpTo)

namespace OrdinaryV89.CubeConductorSpec

noncomputable section

def localProductMeanType :=
  ∀ {_j : ℕ} {q : ℕ}, DirichletCharacter ℂ q → ArithmeticSequence →
    ℝ → ℝ → (ℕ → ℂ) → ℕ → ℝ

/-- The mean over positive integer cubes of the product of the absolute local
correlations at primes up through the cutoff. -/
def localProductMean {j q : ℕ} (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence)
    (τ R : ℝ) (z : ℕ → ℂ) (N : ℕ) : ℝ :=
  finiteAverage (CubeFactorsSpec.positiveCubes j N) fun c =>
    ∏ p : LocalUniformity.PadicSpec.cutoffPrimes R,
      letI : Fact p.val.val.Prime := ⟨p.val.property⟩
      ‖CubeFactorsSpec.localCubeIntegral p.val.val
        (CubeFactorsSpec.localFactor ξ f τ p.val.val (z p.val.val)) c‖

/-- The conductor bound from the local product in the proof of Proposition
30.1. The bounds on the conductor and the required length depend only on
the cube order and the positive mean threshold. -/
def boundedConductorStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ Q N₀ : ℕ, 1 ≤ Q ∧
      ∀ N : ℕ, N₀ ≤ N →
      ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
      ∀ (f : ArithmeticSequence), OneBounded f → Multiplicative f →
      ∀ (τ R : ℝ), (q : ℝ) ≤ R →
      ∀ z : ℕ → ℂ, (∀ p ∈ primesUpTo R, ‖z p‖ ≤ 1) →
      δ ≤ localProductMean (j := j) ξ f τ R z N → ξ.conductor ≤ Q

/-- The same conductor bound for the product including the real factor, as
used in the proof of the local inversion theorem in Section 30. -/
def boundedConductorOfFactorProductStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ Q N₀ : ℕ, 1 ≤ Q ∧
      ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ArithmeticSequence), OneBounded f → Multiplicative f →
      ∀ (X : ℝ), 0 < X →
      ∀ a : ModelPair, (a.xi.character.conductor : ℝ) ≤ modelCutoff X →
      ∀ z : ℕ → ℂ, (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
      δ ≤ CubeFactorsSpec.factorProductMean (j := j) f X a z N → a.xi.character.conductor ≤ Q

end
end OrdinaryV89.CubeConductorSpec
