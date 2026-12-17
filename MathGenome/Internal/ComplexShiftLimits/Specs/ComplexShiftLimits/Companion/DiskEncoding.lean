import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DiskCodes

namespace ComplexShiftLimits.Companion.DiskEncodingSpec

open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords (Record PositiveRecord Factors shiftBy dilate reverseDilation)
open DiskCodesSpec (encode decode)

def diskCircleEquivStatement : Prop :=
  Nonempty (K ≃ᵐ Circle)

def measurableEncodeStatement : Prop :=
  ∀ {k : ℕ} (e : K ≃ᵐ Circle), Measurable (encode (k := k) e)

def measurableDecodeStatement : Prop :=
  ∀ {k : ℕ} (e : K ≃ᵐ Circle), Measurable (decode (k := k) e)

def decodeEncodeStatement : Prop :=
  ∀ {k : ℕ} (e : K ≃ᵐ Circle), Function.LeftInverse (decode (k := k) e) (encode e)

def encodeUnitStatement : Prop :=
  ∀ {k : ℕ} (e : K ≃ᵐ Circle) (y : PositiveRecord k) j a b,
    ‖((encode e y).val.2.2.2 j a b : ℂ)‖ = 1

def encodeDecodeStatement : Prop :=
  ∀ {k : ℕ} (e : K ≃ᵐ Circle) (y : PositiveRecord k),
    (∀ j a b, ‖(y.val.2.2.2 j a b : ℂ)‖ = 1) → encode e (decode e y) = y

/-- Commutation with an ambient action restricted to positive finite time. -/
def CommutesWith {k : ℕ} (F : Record k → Record k) (e : K ≃ᵐ Circle) : Prop :=
  ∀ (y : PositiveRecord k), ∃ h : F y.val ∈ OrdinaryV89.AffineRecords.positiveTime,
    (encode e ⟨F y.val, h⟩).val = F (encode e y).val ∧
    (decode e ⟨F y.val, h⟩).val = F (decode e y).val

/-- Includes both the shift and its inverse by taking (i=1) and (i=-1). -/
def shiftCommutesStatement : Prop :=
  ∀ {k : ℕ} (e : K ≃ᵐ Circle) (i : ℤ), CommutesWith (shiftBy (k := k) i) e

def dilateCommutesStatement : Prop :=
  ∀ {k : ℕ} (e : K ≃ᵐ Circle) (v : Factors k) (c : ℕ+),
    CommutesWith (dilate v c) e

/-- The commutation identity holds on the ambient extension, hence on the
divisibility class where the reverse is used. -/
def reverseDilationCommutesStatement : Prop :=
  ∀ {k : ℕ} (e : K ≃ᵐ Circle) (v : Factors k) (c : ℕ+),
    CommutesWith (reverseDilation v c) e

end ComplexShiftLimits.Companion.DiskEncodingSpec
