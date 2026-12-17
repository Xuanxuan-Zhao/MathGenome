import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.HaarPrescribedSpec

/-- A single phase retains the prescribed prime values and converges on all
cutoffs to Haar observations independent of the residue and position marks. -/
def prescribedPrimeHaarStatement : Prop :=
  ∀ (S : Finset Nat.Primes) (v : S → Circle),
    ∃ f : ShiftSpec.Phase, (∀ p : S, f p.val.val = v p) ∧
      Tendsto (ShiftSpec.markedEmpiricalLaw f.circleExtend)
        atTop (𝓝 (PhaseModelSpec.phaseModelMarkedLaw .haar))

end ComplexShiftLimits.HaarPrescribedSpec
