import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFields
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

open Filter MeasureTheory Set
open scoped ENNReal

namespace OrdinaryV89.AffineReferenceSpec

open AffineFieldsSpec AffineModelSpec AffineRecords CodingModelSpec

noncomputable section

variable {k : ℕ} {v : Factors k}

def prefixWeight (A : Model v) (t : Cutoff) : PositiveRecord k → ℝ≥0∞ :=
  (A.prefixModel.toPrefixData.cutoffEvent t).indicator
    (fun y => ENNReal.ofReal (Real.exp (A.prefixModel.u y) / t.val))

def prefixWeightType := ∀ {k : ℕ} {v : Factors k},
  Model v → Cutoff → PositiveRecord k → ℝ≥0∞

def referenceProbabilityStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v), IsProbabilityMeasure (reference A)

def referenceEquivalenceStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v),
    let P := A.prefixModel.toPrefixData
    (reference A ≪ CodingRawSpec.raw P ∧ CodingRawSpec.raw P ≪ reference A) ∧
    (reference A ≪ P.reference ∧ P.reference ≪ reference A)

def prefixDensityStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (t : Cutoff),
    Measurable (prefixWeight A t) ∧
    (∀ y, prefixWeight A t y ≤ ENNReal.ofReal (Real.exp t.val / t.val)) ∧
    A.prefixModel.M t = (reference A).withDensity (prefixWeight A t) ∧
    (A.prefixModel.M t).rnDeriv (reference A) =ᵐ[reference A] prefixWeight A t

def dilationNonsingularStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (a : ℕ+),
    QuasiMeasurePreserving (A.prefixModel.D a) (reference A) (reference A)

def shiftNonsingularStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (i : ℤ),
    MeasurePreserving (shiftAt A i) (reference A) (reference A)

/-- Taking all scales or the scales of a finite set of primes gives the two
invariant fields of Section 17. The equivalence also holds for unbounded observables. -/
def measurableInvariantStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (scales : Set ℕ+)
    {E : Type*} [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    (F : PositiveRecord k → E),
    Measurable[dilationInvariantUnder A scales] F ↔
      Measurable[completedSpace A] F ∧
      ∀ a ∈ scales, F ∘ A.prefixModel.D a =ᵐ[reference A] F

def testFieldSubsetStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v), testField A ≤ dilationInvariant A

def centralReadingStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k),
    Measurable[dilationInvariant A] (fun y => centralReading j y.val) ∧
    ∀ᵐ y ∂reference A, ‖centralReading j y.val‖ = 1

def projectedReadingStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k),
    Measurable[testField A] (projectedReading A j) ∧
    (∀ᵐ y ∂reference A, ‖projectedReading A j y‖ ≤ 1) ∧
    ∀ a : ℕ+, projectedReading A j ∘ A.prefixModel.D a =ᵐ[reference A] projectedReading A j

/-- Completed-measurable observables admit simultaneous Borel representatives
at the original points and at their images under prescribed nonsingular maps.
The set also has full mass at every prefix cutoff by absolute continuity. -/
def commonVersionsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v)
    {ι η E : Type*} [Countable ι] [Countable η]
    [MeasurableSpace E] [StandardBorelSpace E]
    (F : ι → PositiveRecord k → E) (T : η → PositiveRecord k → PositiveRecord k),
    (∀ i, Measurable[completedSpace A] (F i)) →
    (∀ a, QuasiMeasurePreserving (T a) (reference A) (reference A)) →
    ∃ (G : ι → PositiveRecord k → E) (B : Set (PositiveRecord k)),
      (∀ i, Measurable (G i)) ∧ MeasurableSet B ∧ reference A Bᶜ = 0 ∧
      (∀ t, A.prefixModel.M t Bᶜ = 0) ∧
      ∀ y ∈ B, (∀ i, F i y = G i y) ∧
        ∀ i a, F i (T a y) = G i (T a y)

end
end OrdinaryV89.AffineReferenceSpec
