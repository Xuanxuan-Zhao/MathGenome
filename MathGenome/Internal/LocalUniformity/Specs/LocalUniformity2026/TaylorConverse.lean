import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Circle

open scoped BigOperators

namespace LocalUniformity.TaylorConverseSpec

/-- A large dyadic character twist forces a uniformly positive mean local
correlation with real polynomial phases of degree at most `j - 1`. -/
def taylorConverseStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∀ (c C Q : ℝ), 0 < c → 1 ≤ C → 1 ≤ Q →
      ∃ η H₀ : ℝ, 0 < η ∧ 1 ≤ H₀ ∧
        ∀ (X H : ℝ), H₀ ≤ H → H ≤ X →
        ∀ (f : ArithmeticSequence), OneBounded f →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q →
        ∀ (χ : DirichletCharacter ℂ q) (τ : ℝ), |τ| ≤ C * (X / H) ^ j →
          c * X ≤
            ‖∑ n ∈ (ShortInterval.mk X X).integers,
              zeroExtend f n * conjugate (characterSequence χ n.toNat) *
                archimedeanTwist (-τ) n.toNat‖ →
          η ≤ CircleSpec.polynomialCorrelation j f X H

end LocalUniformity.TaylorConverseSpec
