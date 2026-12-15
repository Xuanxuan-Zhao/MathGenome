import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rough

namespace OrdinaryV89.RoughMeanSpec

open LocalUniformity LocalUniformity.RoughSpec Set

/-- Uniform rough mean estimate, including the function that vanishes on positive inputs. -/
def roughHalaszStatement : Prop := LocalUniformity.RoughSpec.roughHalaszStatement

/-- Uniform logarithmic estimate and nonvanishing at the stated abscissa. -/
def roughLogStatement : Prop := LocalUniformity.RoughSpec.roughLogStatement

/-- The infimum in the rough mean bound is a minimum on the frequency interval. -/
def minimumDistanceAttainedStatement : Prop :=
  ∀ (X R : ℝ) (b : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v T : ℝ), 0 ≤ T →
    ∃ β ∈ Icc (-T) T,
      minimumDistance X R b ψ v T = roughDistanceSq X R b ψ (v + β) ∧
        ∀ t ∈ Icc (-T) T,
          roughDistanceSq X R b ψ (v + β) ≤ roughDistanceSq X R b ψ (v + t)

end OrdinaryV89.RoughMeanSpec
