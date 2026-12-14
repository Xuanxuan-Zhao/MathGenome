import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize

namespace LocalUniformity.InvDualAverageSpec

/-- The dual averaging step in the one-variable inverse conclusion.
The same input exponent bounds the inverse correlation threshold and all test
parameters. The output exponent is chosen before the length and the sequences. -/
def statement.{u,v} : Prop :=
  ∀ (t K : ℕ), 1 ≤ t → ∃ C : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → 0 < N →
    let I : ShortInterval := ⟨0, N⟩
    ∀ (a₁ a₂ : IntegerSequence) (c : ℤ → IntegerSequence),
      OneBoundedOnIntegers a₁ → OneBoundedOnIntegers a₂ →
      (∀ n ∉ I.integers, a₁ n = 0) → (∀ n ∉ I.integers, a₂ n = 0) →
      (∀ h ∈ I.integers, ControlledSpec.HasTestBounds.{u,v} (t - 1)
        (InvSizeSpec.power A K) (InvSizeSpec.Q A K) (InvSizeSpec.Q A K) (c h)) →
      InvSizeSpec.precision A K ≤
        finiteAverage I.integers (fun h =>
          ‖finiteAverage I.integers (fun n => a₁ (n + h) * a₂ n * c h n)‖) →
      InvSizeSpec.precision A C ≤ CubeSpec.intervalGowers (t + 1) I a₁

end LocalUniformity.InvDualAverageSpec
