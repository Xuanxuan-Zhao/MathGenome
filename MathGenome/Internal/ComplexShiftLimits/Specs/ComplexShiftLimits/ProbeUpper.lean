import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalStrength

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ProbeUpperSpec

open ShiftSpec
open EntropySpec (observedField)

noncomputable section

/-- The norm of the conditional mean on the completed observation space of X. -/
def observedHarmonicNorm (X : ProcessLaw ℂ) (I : Set ℤ) (b : ℤ) : ℝ :=
  let P : Measure (Path ℂ) := X
  ∫ x, ‖P.completion[fun y => ProbeSpec.phaseHarmonic b (y 0) |
    @observedField (Path ℂ) ℂ MeasurableSpace.pi _ P id I] x‖ ∂P.completion

/-- Each fixed order of the twisted-mean test is bounded by the conditional
prediction norm along the very cutoffs defining the nonzero finite law. -/
def probeUpperStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (X : ProcessLaw ℂ) (b : ℤ) (J : Positive),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X →
    X ≠ ComplexModelSpec.zeroComplexLaw → b ≠ 0 →
    ∀ I ∈ ({ConditionalStrengthSpec.strictPast, ConditionalStrengthSpec.otherSites} : Set (Set ℤ)),
      limsup (fun j => ProbeSpec.harmonicProbe b J f (N j)) atTop ≤ observedHarmonicNorm X I b

end
end ComplexShiftLimits.ProbeUpperSpec
