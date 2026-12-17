import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayProjection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DiskCodes

namespace ComplexShiftLimits.Companion.ArrayProjection

open MeasureTheory
open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)

noncomputable section

abbrev reference := @ArrayProjectionSpec.reference
abbrev completedSpace := @ArrayProjectionSpec.completedSpace
abbrev completedReference := @ArrayProjectionSpec.completedReference
abbrev dilationInvariant := @ArrayProjectionSpec.dilationInvariant
abbrev primeDilationInvariant := @ArrayProjectionSpec.primeDilationInvariant
abbrev project := @ArrayProjectionSpec.project
abbrev IsTest := @ArrayProjectionSpec.IsTest
abbrev testField := @ArrayProjectionSpec.testField

variable {k : ℕ} {v : Factors k}

def reading (e : K ≃ᵐ Circle) (j : Fin k) (a : ℕ+) (b : ℤ) (y : PositiveRecord k) : ℂ :=
  (DiskCodes.decodeReading e (y.val.2.2.2 j a b) : ℂ)

def centralReading (e : K ≃ᵐ Circle) (j : Fin k) : PositiveRecord k → ℂ :=
  reading e j 1 0

def shiftedReading (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k) (i : ℤ) :
    PositiveRecord k → ℂ :=
  centralReading e j ∘ OrdinaryV89.AffineFieldsSpec.shiftAt A i

def projectedReading (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k) : PositiveRecord k → ℂ :=
  condExp (testField A) (completedReference A) (centralReading e j)

def shiftedProjectedReading (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k) (i : ℤ) :
    PositiveRecord k → ℂ :=
  projectedReading e A j ∘ OrdinaryV89.AffineFieldsSpec.shiftAt A i

theorem normReadingLeOne : ArrayProjectionSpec.normReadingLeOneStatement := by
  intro k e j a b y
  exact (DiskCodes.decodeReading e (y.val.2.2.2 j a b)).property

end

end ComplexShiftLimits.Companion.ArrayProjection
