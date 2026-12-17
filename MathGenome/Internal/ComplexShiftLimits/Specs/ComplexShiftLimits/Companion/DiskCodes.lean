import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayRecords

namespace ComplexShiftLimits.Companion.DiskCodesSpec

open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords (PositiveRecord)

noncomputable section

/-- Encode a disk reading as a circle point viewed inside the same disk. -/
def encodeReading (e : K ≃ᵐ Circle) (x : K) : K :=
  ⟨(e x : ℂ), (Circle.norm_coe (e x)).le⟩

/-- Decode a unit reading and use the fixed disk value zero elsewhere. -/
def decodeReading (e : K ≃ᵐ Circle) (x : K) : K :=
  if h : ‖(x : ℂ)‖ = 1 then
    e.symm ⟨(x : ℂ), mem_sphere_zero_iff_norm.mpr h⟩
  else
    ⟨0, by change ‖(0 : ℂ)‖ ≤ 1; simp⟩

/-- Encode the readings of a positive-time record, keeping its other data. -/
def encode {k : ℕ} (e : K ≃ᵐ Circle) (y : PositiveRecord k) : PositiveRecord k :=
  ⟨(y.val.1, y.val.2.1, y.val.2.2.1, fun j a b => encodeReading e (y.val.2.2.2 j a b)),
    y.property⟩

/-- Decode each reading of a positive-time record, keeping its other data. -/
def decode {k : ℕ} (e : K ≃ᵐ Circle) (y : PositiveRecord k) : PositiveRecord k :=
  ⟨(y.val.1, y.val.2.1, y.val.2.2.1, fun j a b => decodeReading e (y.val.2.2.2 j a b)),
    y.property⟩

abbrev encodeReadingType := type_of% @encodeReading
abbrev decodeReadingType := type_of% @decodeReading
abbrev encodeType := type_of% @encode
abbrev decodeType := type_of% @decode

end

end ComplexShiftLimits.Companion.DiskCodesSpec
