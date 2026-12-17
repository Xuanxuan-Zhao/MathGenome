import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Approximation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerIndex

open Filter
open scoped Topology

namespace ComplexShiftLimits.PowerApproximationSpec

universe u

/-- Equation (approx) for the positive power index of a prescribed ordinary
shift limit. The same extraction retains every convergent sequence of joint data
indexed by the original cutoffs. -/
def powerApproximationStatement : Prop :=
  ∀ (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (X : ShiftSpec.ProcessLaw Circle),
    ShiftSpec.IsShiftLimitAlong (fun _ => f.circleExtend) N X →
    0 < PowerIndexSpec.powerIndex X →
    ∃ (σ : ℕ → ℕ) (χ : ResidueSpec.ModelCharacter) (t : ℕ → ℝ) (C : ℝ),
      StrictMono σ ∧
      ShiftSpec.IsShiftLimitAlong (fun _ => f.circleExtend) (N ∘ σ) X ∧
      (∀ j, ShiftSpec.delta (N (σ j) : ℕ) (f ^ PowerIndexSpec.powerIndex X)
          (ResidueSpec.characterStar χ * ShiftSpec.twist (t j)) ≤ C ∧
        |t j| ≤ ((N (σ j) : ℕ) : ℝ) ^ C) ∧
      (∀ {E : Type u} [TopologicalSpace E] {data : ℕ → E} {L : E},
        Tendsto data atTop (𝓝 L) → Tendsto (data ∘ σ) atTop (𝓝 L))

end ComplexShiftLimits.PowerApproximationSpec
