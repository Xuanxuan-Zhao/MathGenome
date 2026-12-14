import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GowersInverse
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled

namespace LocalUniformity.ResultISpec

open InvSizeSpec

/-- Result I on any integer translate of `[N]`. A fixed lower bound on the
Gowers norm gives bounds uniform in the location, length and input function. -/
def inverseStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℕ,
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∀ (N : ℕ) (r : ℤ), LongEnough (inverseParameter δ) C N →
        ∀ b : IntegerSequence,
          (∀ n ∈ (ShortInterval.mk (r : ℝ) (N : ℝ)).integers, ‖b n‖ ≤ 1) →
          δ ≤ CubeSpec.intervalGowers s ⟨(r : ℝ), (N : ℝ)⟩ b →
          ∃ a : IntegerSequence,
            ControlledSpec.IsInverseTestAt.{0,0} (s - 1) (inverseParameter δ) (C : ℝ) a ∧
            Real.exp (-power (inverseParameter δ) C) ≤
              ‖finiteAverage (ShortInterval.mk (r : ℝ) (N : ℝ)).integers
                (fun n => b n * conjugate (a n))‖

/-- Uniform bounds for thresholds at least `1 / exp (t ^ p)`. The length
condition holds eventually whenever `log N` exceeds all fixed powers of `t`. -/
def movingThresholdStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ p : ℕ, ∃ C : ℕ,
    ∀ t : ℝ, 2 ≤ t → ∀ δ : ℝ, Real.exp (-(t ^ p)) ≤ δ → δ < 1 / 2 →
      ∀ (N : ℕ) (r : ℤ), LongEnough t C N →
        ∀ b : IntegerSequence,
          (∀ n ∈ (ShortInterval.mk (r : ℝ) (N : ℝ)).integers, ‖b n‖ ≤ 1) →
          δ ≤ CubeSpec.intervalGowers s ⟨(r : ℝ), (N : ℝ)⟩ b →
          ∃ a : IntegerSequence,
            ControlledSpec.IsInverseTestAt.{0,0} (s - 1) t (C : ℝ) a ∧
            Real.exp (-power t C) ≤
              ‖finiteAverage (ShortInterval.mk (r : ℝ) (N : ℝ)).integers
                (fun n => b n * conjugate (a n))‖

end LocalUniformity.ResultISpec
