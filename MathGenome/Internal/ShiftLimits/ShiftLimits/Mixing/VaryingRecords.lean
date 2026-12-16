import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingRecords

namespace ShiftLimits.Mixing.VaryingRecords

noncomputable section

abbrev factorsOfPhases := @VaryingRecordsSpec.factorsOfPhases
abbrev rowLaw := @VaryingRecordsSpec.rowLaw
abbrev ConvergesAt := @VaryingRecordsSpec.ConvergesAt
abbrev PrefixLimits := @VaryingRecordsSpec.PrefixLimits
abbrev oneFactors := VaryingRecordsSpec.oneFactors
abbrev Model := VaryingRecordsSpec.Model
abbrev Realizes := @VaryingRecordsSpec.Realizes

theorem sample_reading : VaryingRecordsSpec.sampleReadingStatement := by
  intro k hk v N n ζ j a b
  rfl

@[simp] theorem oneFactors_phase (k : ℕ) (hk : 2 ≤ k) (j : Fin k) (c : ℕ+) :
    OrdinaryV89.AffineRecords.phase (oneFactors k hk) j c = 1 := by
  apply Subtype.ext
  rfl

end

end ShiftLimits.Mixing.VaryingRecords
