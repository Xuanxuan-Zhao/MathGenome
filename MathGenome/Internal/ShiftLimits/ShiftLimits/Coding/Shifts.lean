import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Shifts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineUnitForms

open Filter OrdinaryV89
open scoped Topology

namespace ShiftLimits.Coding.Shifts

/-- Cancellation of the weighted ordinary average for arbitrary distinct signed shifts. -/
theorem shifts : ShiftsSpec.shiftsStatement := by
  intro k hk v hmul hunit htest h hinj ψ hψ d hd hperiod
  let factors : AffineRecords.Factors k := ⟨hk, v, hmul, hunit⟩
  have hzero := AffineShifts.shifts factors htest h hinj ψ hψ ⟨d, hd⟩ hperiod
  simpa only [factors, prefixAverage, prefixIndices, Nat.floor_natCast,
    LocalUniformity.initialSegment, Complex.ofReal_natCast] using hzero

/-- Cancellation for affine forms, using the common-dilation reduction and the
positive-argument prefix identity to express the result with zero extension. -/
theorem unitForms : ShiftsSpec.unitFormsStatement := by
  intro k hk v hmul hunit htest L hinj ψ hψ
  let factors : AffineRecords.Factors k := ⟨hk, v, hmul, hunit⟩
  have hreal := AffineUnitForms.unitForms factors htest L hinj ψ hψ
  have hzero := hreal.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  change Tendsto (fun N : ℕ => positiveAffinePrefixAverage (N : ℝ) L v ψ)
    atTop (𝓝 0) at hzero
  refine hzero.congr (fun N => ?_)
  have hprefix :
      positiveAffinePrefixAverage (N : ℝ) L v ψ =
        prefixAverage (N : ℝ) (fun n => ψ n * affineProduct L v n) :=
    positiveAffinePrefixAverage_eq (N : ℝ) L v ψ
  simpa only [prefixAverage, prefixIndices, Nat.floor_natCast,
    LocalUniformity.initialSegment, Complex.ofReal_natCast] using hprefix

end ShiftLimits.Coding.Shifts
