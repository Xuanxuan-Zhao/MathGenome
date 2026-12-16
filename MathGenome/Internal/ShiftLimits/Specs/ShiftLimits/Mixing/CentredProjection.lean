import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Centred

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ShiftLimits.CentredProjectionSpec

open OrdinaryV89.AffineRecords (PositiveRecord)
open OrdinaryV89.AffineFieldsSpec (reference dilationInvariant shiftAt IsTest)
open OrdinaryV89.CodingModelSpec (Cutoff)
open VaryingRecordsSpec (Model)

noncomputable section

variable {k : ℕ} {hk : 2 ≤ k}

/-- Use the rotated record letter, or remove its independent circle phase. -/
def removePhase (unphase : Bool) (j : Fin k) (y : PositiveRecord k) (z : ℂ) : ℂ :=
  if unphase then conj (y.val.2.2.1 j : ℂ) * z else z

def phasesFixedStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (c : ℕ+) (i : ℤ) (y : PositiveRecord k),
    (A.prefixModel.D c y).val.2.2.1 = y.val.2.2.1 ∧
      (shiftAt A i y).val.2.2.1 = y.val.2.2.1

def readingPropertiesStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ), ‖μ‖ ≤ 1 →
    ∀ (projected unphase : Bool),
      let F := fun j y => removePhase unphase j y
        (if projected then CentredSpec.projectedReading A μ j y
         else CentredSpec.originalReading μ j y)
      (∀ j, Measurable[dilationInvariant A] (F j)) ∧
      ∀ᵐ y ∂reference A, ∀ (j : Fin k) (c : ℕ+) (i : ℤ),
        ‖F j (shiftAt A i y)‖ ≤ 1 ∧
        F j (A.prefixModel.D c y) = F j y ∧
        F j (shiftAt A ((c.val : ℤ) * i) (A.prefixModel.D c y)) = F j (shiftAt A i y)

def residualStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ)
    (t : Cutoff) (j : Fin k) (unphase : Bool) (F : PositiveRecord k → ℂ), IsTest A F →
    let R := fun y => removePhase unphase j y
      (CentredSpec.originalReading μ j y - CentredSpec.projectedReading A μ j y)
    A.prefixModel.toPrefixData.expectation t (fun y => R y * F y) = 0 ∧
    A.prefixModel.toPrefixData.expectation t (fun y => conj (R y) * F y) = 0

def projectedCorrelationStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ), ‖μ‖ ≤ 1 →
    ∀ (h : Fin k → ℤ), Function.Injective h →
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => ∏ j, conj (y.val.2.2.1 j : ℂ) *
        CentredSpec.projectedReading A μ j (shiftAt A (h j) y)) =
      CentredSpec.correlation A μ h

end

end ShiftLimits.CentredProjectionSpec
