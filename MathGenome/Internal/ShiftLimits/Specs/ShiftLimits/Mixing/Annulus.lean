import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.ModelError
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.NonzeroModel
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.SmallPrimeModel

open Filter
open scoped Topology

namespace ShiftLimits.Mixing.AnnulusSpec

/-- The upper limit is taken at each fixed dilation and each fixed positive
word length. The constant works for all rows and all fixed dilations. -/
def centredBound : Prop :=
  ∀ (select : ModelErrorSpec.TieRule), ModelErrorSpec.IsTieRule select →
    ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
      Tendsto (fun m : ℕ ↦ C * (ModelErrorSpec.delta select s m +
        (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹))) atTop (𝓝 0) ∧
      ∀ (N : ℕ → ℕ) (f : ℕ → Phase) (α : ℝ), 0 < α →
        Phase.RowConditions N f → ∀ m : ℕ, 1 ≤ m →
        limsup (fun j ↦
          let X := (NonzeroModelSpec.scale α (N j) : ℝ)
          let A := SmallPrimeModel.intervalMean X (f j).toArithmeticSequence
          OrdinaryV89.dyadicCubeAverage s m
            (fun n ↦ (f j).toArithmeticSequence n - A) X) atTop ≤
          C * (ModelErrorSpec.delta select s m + (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹))

end ShiftLimits.Mixing.AnnulusSpec
