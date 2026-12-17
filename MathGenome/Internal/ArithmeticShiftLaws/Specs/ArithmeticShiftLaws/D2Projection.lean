import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ArithmeticShiftLaws.D2ProjectionSpec

open DAffineDataSpec
open OrdinaryV89 (K ProfiniteInt)
open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.CodingModelSpec (Cutoff)

noncomputable section

/-- The completed field of projected tests lies inside the dilation-invariant field. -/
def testFieldSubsetStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v), testField A ≤ dilationInvariant A

/-- Decoded central readings are dilation-invariant and bounded by one. -/
def centralReadingStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k),
    Measurable[dilationInvariant A] (centralReading e j) ∧
    (∀ᵐ y ∂reference A, ‖centralReading e j y‖ ≤ 1) ∧
    ∀ a : ℕ+, centralReading e j ∘ A.prefixModel.D a =ᵐ[reference A] centralReading e j

/-- Conditioning gives a bounded test-field observable invariant under every dilation. -/
def projectedReadingStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k),
    Measurable[testField A] (projectedReading e A j) ∧
    (∀ᵐ y ∂reference A, ‖projectedReading e A j y‖ ≤ 1) ∧
    ∀ a : ℕ+, projectedReading e A j ∘ A.prefixModel.D a =ᵐ[reference A] projectedReading e A j

/-- The difference between a reading and its projection has zero response to each test. -/
def zeroResponseStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
    (t : Cutoff) (j : Fin k) (F : PositiveRecord k → ℂ), IsTest A F →
    A.prefixModel.toPrefixData.expectation t
      (fun y => (centralReading e j y - projectedReading e A j y) * F y) = 0

/-- The same zero response holds for the conjugated difference. -/
def conjugateZeroResponseStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
    (t : Cutoff) (j : Fin k) (F : PositiveRecord k → ℂ), IsTest A F →
    A.prefixModel.toPrefixData.expectation t
      (fun y => conj (centralReading e j y - projectedReading e A j y) * F y) = 0

/-- At distinct shifts one can project any subset of sites, with independent conjugation choices. -/
def productReplacementStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (t : Cutoff)
    (h : Fin k → ℤ), Function.Injective h →
    ∀ (φ : ℝ × ProfiniteInt × Phases k → ℂ), Measurable φ →
    (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
    ∀ (c : Fin k → Bool) (s : Finset (Fin k)),
    let product (sites : Finset (Fin k)) (y : PositiveRecord k) :=
      φ (testCoordinates A y) * ∏ j, (
        let x := if j ∈ sites then shiftedProjectedReading e A j (h j) y
          else shiftedReading e A j (h j) y
        if c j then conj x else x)
    A.prefixModel.toPrefixData.expectation t (product s) =
      A.prefixModel.toPrefixData.expectation t (product ∅)

/-- The original weighted correlation at the quarter-prefix also holds for the projected readings. -/
def periodicCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
    (h : Fin k → ℤ), Function.Injective h →
    ∀ (d : ℕ+) (ψ : AArrayDataSpec.PeriodicWeight d) (γ : ℂ),
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => periodicResidueWeight ψ (A.prefixModel.z y) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedReading e A j (h j) y) = γ →
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => periodicResidueWeight ψ (A.prefixModel.z y) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedProjectedReading e A j (h j) y) = γ

end

end ArithmeticShiftLaws.D2ProjectionSpec
