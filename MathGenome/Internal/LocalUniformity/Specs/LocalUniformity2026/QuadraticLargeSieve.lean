import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveNorm

namespace LocalUniformity.Eisenstein.QuadraticLargeSieveSpec

open SieveNormSpec

/-- The quadratic large sieve on good squarefree ideals in dyadic norm bands. -/
def largeSieveStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)),
    ValidExclusions moduli S →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → ∀ z : Band S N → ℂ,
        outputMass (M := M) z ≤ C * (2 * M * N) ^ ε * (M + N) * mass z

end LocalUniformity.Eisenstein.QuadraticLargeSieveSpec
