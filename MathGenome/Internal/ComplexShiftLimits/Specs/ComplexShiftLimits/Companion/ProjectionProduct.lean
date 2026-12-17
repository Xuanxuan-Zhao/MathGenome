import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayResponse

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ComplexShiftLimits.Companion.ProjectionProductSpec

open OrdinaryV89 (K ProfiniteInt)
open OrdinaryV89.AffineRecords (Factors Phases PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineFieldsSpec (shiftAt testCoordinates)
open OrdinaryV89.CodingModelSpec (Cutoff)
open ArrayProjectionSpec

noncomputable section

/-- Conjugation of a reading, selected independently at each site. -/
def orient (c : Bool) (x : ℂ) : ℂ := if c then conj x else x

/-- Select the projected readings at exactly the sites in `s`. -/
def siteReading {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
    (c : Fin k → Bool) (s : Finset (Fin k)) (j : Fin k) (y : PositiveRecord k) : ℂ :=
  orient (c j) (if j ∈ s then projectedReading e A j y else centralReading e j y)

/-- A finite product at distinct signed shifts with a bounded marked weight. -/
def productReplacementStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (t : Cutoff)
    (h : Fin k → ℤ), Function.Injective h →
    ∀ (φ : ℝ × ProfiniteInt × Phases k → ℂ), Measurable φ →
    (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
    ∀ (c : Fin k → Bool) (s : Finset (Fin k)),
    A.prefixModel.toPrefixData.expectation t
      (fun y => φ (testCoordinates A y) *
        ∏ j, siteReading e A c s j (shiftAt A (h j) y)) =
    A.prefixModel.toPrefixData.expectation t
      (fun y => φ (testCoordinates A y) *
        ∏ j, siteReading e A c ∅ j (shiftAt A (h j) y))

/-- A periodic weight is read from the actual residue modulo its positive period. -/
def periodicCorrelationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
    (h : Fin k → ℤ), Function.Injective h →
    ∀ (d : ℕ+) (ψ : ZMod (d : ℕ) → ℂ) (γ : ℂ),
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => ψ (OrdinaryV89.ProfiniteInt.residue d (A.prefixModel.z y)) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedReading e A j (h j) y) = γ →
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => ψ (OrdinaryV89.ProfiniteInt.residue d (A.prefixModel.z y)) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedProjectedReading e A j (h j) y) = γ

abbrev zeroResponseStatement := ArrayResponseSpec.replacementStatement
abbrev conjugateZeroResponseStatement := ArrayResponseSpec.conjugateReplacementStatement

end

end ComplexShiftLimits.Companion.ProjectionProductSpec
