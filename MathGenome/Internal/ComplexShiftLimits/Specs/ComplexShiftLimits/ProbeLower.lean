import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalStrength
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexNecessity

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ProbeLowerSpec

open ShiftSpec ConditionalStrengthSpec

noncomputable section

/-- The (L^1) norm on the observed law, using the completed field of the indicated sites. -/
def observedHarmonicNorm (X : ProcessLaw ℂ) (I : Set ℤ) (b : ℤ) : ℝ :=
  let P : Measure (Path ℂ) := X
  let F := EntropySpec.observedField P (id : Path ℂ → Path ℂ) I
  ∫ x, ‖P.completion[fun y => ProbeSpec.phaseHarmonic b (y 0) | F] x‖ ∂P.completion

/-- The lower bound holds for every sequence of probe budgets tending to infinity. -/
def probeLowerStatement : Prop :=
  ∀ (f : Positive → ℂ) (N J : ℕ → Positive) (X : ProcessLaw ℂ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X →
    X ≠ ComplexModelSpec.zeroComplexLaw →
    Tendsto (fun j => (J j : ℕ)) atTop atTop →
    ∀ b : ℤ, b ≠ 0 → ∀ I ∈ ({strictPast, otherSites} : Set (Set ℤ)),
      observedHarmonicNorm X I b ≤ liminf (fun j => ProbeSpec.harmonicProbe b (J j) f (N j)) atTop

end
end ComplexShiftLimits.ProbeLowerSpec
