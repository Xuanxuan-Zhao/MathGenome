import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.SmallPrimeModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter
open scoped Topology

namespace ShiftLimits.SmallCube.Spec

/-- The local word averages of the small-prime phase centred by its own dyadic
mean, with the upper limit taken at each fixed word length. -/
def centredBound : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ → ℕ) (w : ℕ → Phase), Tendsto X atTop atTop →
      (∀ k p : ℕ, p.Prime → SmallPrimeModel.cutoff (X k : ℝ) < (p : ℝ) → w k p = 1) →
      Phase.PrimeConvergence w →
      ∀ m : ℕ, 1 ≤ m →
        limsup (fun k ↦
          let β := SmallPrimeModel.intervalMean (X k : ℝ) (w k).toArithmeticSequence
          OrdinaryV89.dyadicCubeAverage s m
            (fun n ↦ (w k).toArithmeticSequence n - β) (X k : ℝ)) atTop ≤
          C * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)

end ShiftLimits.SmallCube.Spec
