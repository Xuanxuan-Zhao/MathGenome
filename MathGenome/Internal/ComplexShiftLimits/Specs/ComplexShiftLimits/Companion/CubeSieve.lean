import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeSieveDensity

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (intervalCubes position)

namespace ComplexShiftLimits.Companion.CubeSieveSpec

def primeCubeCountType := ℕ → ℕ → ℕ

/-- Count integer cubes whose vertices are prime and belong to `(P, 2P]`.
Zero steps and repeated vertices are allowed. -/
noncomputable def primeCubeCountValue : primeCubeCountType := by
  classical
  exact fun s P => ((intervalCubes s ⟨(P : ℝ), (P : ℝ)⟩).filter
    fun c => ∀ ω : CubeVertex s, (position c.1 c.2 ω).natAbs.Prime).card

/-- Selberg's upper bound with the sixth-power boundary error and
the real cutoff `L = P^(1/10)`. -/
def primeCubeBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : ℕ, 0 < P →
      (primeCubeCountValue s P : ℝ) ≤
        (P : ℝ) * (2 * (P : ℝ) + 1)^s / CubeSieveDensitySpec.truncatedValue s P +
          C * (P : ℝ)^s * ((P : ℝ) ^ (1 / 10 : ℝ))^6

end ComplexShiftLimits.Companion.CubeSieveSpec
