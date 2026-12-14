import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Padic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

namespace LocalUniformity.LargePrimeSpec

/-- Uniform local cube estimate at a prime divisor of the primitive conductor.
The constant depends only on the cube order. -/
def statement : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ), 0 < N →
    ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q), ξ.IsPrimitive →
    ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
      (∃ n : ℕ, 0 < n ∧ f n ≠ 0) →
    ∀ (τ : ℝ) (p : ℕ) [Fact p.Prime], p ∣ q →
    ∀ (atZero : ℂ), ‖atZero‖ ≤ 1 →
      ((∑ c ∈ CubeDataSpec.cubes j N,
        ‖PadicSpec.localCubeIntegral p (PadicSpec.localFactor ξ f τ p atZero) c‖) /
          ((CubeDataSpec.cubes j N).card : ℝ)) ≤
        C * ((N : ℝ)⁻¹ + (p : ℝ)⁻¹) +
          (if q.factorization p = 1 then C / Real.sqrt (p : ℝ) else 0)

end LocalUniformity.LargePrimeSpec
