import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayProjection

open MeasureTheory
open scoped ComplexConjugate

namespace ComplexShiftLimits.Companion.ArrayResponseSpec

open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.CodingModelSpec (Cutoff)
open ArrayProjectionSpec

def testFieldSubsetStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v), testField A ≤ dilationInvariant A

def centralReadingStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k),
    Measurable[dilationInvariant A] (centralReading e j) ∧
    (∀ᵐ y ∂reference A, ‖centralReading e j y‖ ≤ 1) ∧
    ∀ a : ℕ+, centralReading e j ∘ A.prefixModel.D a =ᵐ[reference A] centralReading e j

def projectedReadingStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k),
    Measurable[testField A] (projectedReading e A j) ∧
    (∀ᵐ y ∂reference A, ‖projectedReading e A j y‖ ≤ 1) ∧
    ∀ a : ℕ+, projectedReading e A j ∘ A.prefixModel.D a =ᵐ[reference A] projectedReading e A j

def replacementStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (t : Cutoff) (j : Fin k)
    (F : PositiveRecord k → ℂ), IsTest A F →
    A.prefixModel.toPrefixData.expectation t
      (fun y => (centralReading e j y - projectedReading e A j y) * F y) = 0

def conjugateReplacementStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (t : Cutoff) (j : Fin k)
    (F : PositiveRecord k → ℂ), IsTest A F →
    A.prefixModel.toPrefixData.expectation t
      (fun y => conj (centralReading e j y - projectedReading e A j y) * F y) = 0

end ComplexShiftLimits.Companion.ArrayResponseSpec
