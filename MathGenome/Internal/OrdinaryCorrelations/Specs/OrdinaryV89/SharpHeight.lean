import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RealCube

open LocalUniformity (AdaptedIntegralBasis FilteredNilmanifold ModelPair NilpotentLieGroup
  modelCutoff modelLog primesUpTo)
open LocalUniformity.AtomSpec (IsFixedObservable localUniformity)
open LocalUniformity.ModelSpec (model)
open OrdinaryV89.CubeFactorsSpec (factorProductMean)

namespace OrdinaryV89.SharpHeightSpec

/-- A fixed positive cube-product mean bounds the height of the same model pair.
The integer length is allowed to differ from the real window length by at most one. -/
def heightOfFactorProductStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ K H₀ : ℝ, 0 < K ∧ 2 ≤ H₀ ∧
      ∀ (f : ArithmeticSequence) (X H : ℝ) (a : ModelPair) (N : ℕ) (z : ℕ → ℂ),
        OneBounded f → H₀ ≤ H → H ≤ X → |(N : ℝ) - H| ≤ 1 →
        (∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1) →
        δ ≤ factorProductMean (j := j) f X a z N →
        |a.tau| ≤ K * (X / H) ^ j

/-- The height estimate with the cube order set by the filtration of the fixed test.
The height constant is uniform in the exponents of the preliminary bounds. -/
def sharpHeightStatement.{u, v} : Prop :=
  ∀ {G : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ K H₀ : ℝ, 0 < K ∧ ∀ A C : ℝ, ∃ X₀ : ℝ,
        ∀ (f : ArithmeticSequence) (X H : ℝ) (a : ModelPair),
          OneBounded f → Multiplicative f → X₀ ≤ X → H₀ ≤ H → H ≤ X →
          η * X * H ≤ localUniformity F (model f X a) X H →
          (a.xi.character.conductor : ℝ) ≤ modelLog X ^ C → |a.tau| ≤ X ^ A →
          |a.tau| ≤ K * (X / H) ^ (k + 1)

end OrdinaryV89.SharpHeightSpec
