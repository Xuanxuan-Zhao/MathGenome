import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BiasMoment
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeFactors

open LocalUniformity (AdaptedIntegralBasis FilteredNilmanifold ModelPair NilpotentLieGroup
  modelCutoff modelLog primesUpTo)
open LocalUniformity.AtomSpec (IsFixedObservable localUniformity)
open LocalUniformity.CubesSpec (integerCentreMean)
open LocalUniformity.ModelSpec (model)
open OrdinaryV89.CubeFactorsSpec (factorProductMean)

namespace OrdinaryV89.RealCubeSpec

/-- Positive bias on real windows yields a positive average of full cubes
with integer centres in `(X, 2 * X]` at one of the lengths that occur. -/
def positiveIntegerCentresStatement.{u, v} : Prop :=
  ∀ {G : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ δ X₀ H₀ : ℝ, 0 < δ ∧
        ∀ (g : ArithmeticSequence) (X H : ℝ),
          OneBounded g → X₀ ≤ X → H₀ ≤ H → H ≤ X →
          η * X * H ≤ localUniformity F g X H →
          ∃ N : ℕ, (N = ⌊H⌋₊ ∨ (0 < Int.fract H ∧ N = ⌊H⌋₊ + 1)) ∧
            |(N : ℝ) - H| ≤ 1 ∧ δ ≤ integerCentreMean (k + 1) g X N

/-- Uniform approximation of the inner centre mean by the real factor
times the product of the prime-local integrals. This includes all lengths
up to `X + 1` and arbitrary one-bounded local values at zero. -/
def uniformSeparationStatement : Prop :=
  LocalUniformity.FactorSeparationSpec.separationStatement

/-- For the same length and model pair, the full cube mean and the mean of
the absolute factor product both have positive lower bounds. The lower
bound and the length threshold depend only on the fixed test and bias. -/
def positiveFactorProductStatement.{u, v} : Prop :=
  ∀ {G : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ δ H₀ : ℝ, 0 < δ ∧ ∀ A C : ℝ, ∃ X₀ : ℝ,
        ∀ (f : ArithmeticSequence) (X H : ℝ) (a : ModelPair),
          OneBounded f → Multiplicative f → X₀ ≤ X → H₀ ≤ H → H ≤ X →
          η * X * H ≤ localUniformity F (model f X a) X H →
          (a.xi.character.conductor : ℝ) ≤ modelLog X ^ C → |a.tau| ≤ X ^ A →
          ∃ N : ℕ, (N = ⌊H⌋₊ ∨ (0 < Int.fract H ∧ N = ⌊H⌋₊ + 1)) ∧
            |(N : ℝ) - H| ≤ 1 ∧ δ ≤ integerCentreMean (k + 1) (model f X a) X N ∧
            ∀ z : ℕ → ℂ, (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
              δ ≤ factorProductMean (j := k + 1) f X a z N

end OrdinaryV89.RealCubeSpec
