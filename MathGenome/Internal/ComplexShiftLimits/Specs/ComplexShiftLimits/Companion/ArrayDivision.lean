import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayActions
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.Companion.ArrayDivisionSpec

open OrdinaryV89 (ArithmeticSequence)
open OrdinaryV89.AffineRecords (Record PositiveRecord time centralReading)
open OrdinaryV89.CodingModelSpec (PrefixModel)
open ArrayDataSpec (ArrayHypothesis)
open ArrayRecordsSpec (PrefixLimits rowLaw shift shiftBy dilate reverseDilation)

noncomputable section

def meanReadingDistanceStatement : Prop :=
  ∀ {k : ℕ} (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (N : ℕ → ℕ)
    (h : ArrayHypothesis N v α) (t : ℝ), 0 < t →
    ∀ (j : Fin k) (a c : ℕ+) (b : ℤ),
      Tendsto (fun l => ∫ y, dist (y.2.2.2 j (a * c) ((c : ℕ) * b) : ℂ)
        (y.2.2.2 j a b : ℂ) ∂rowLaw α v h.2.2.1 N l t) atTop (𝓝 0)

def scaledReadingsStatement : Prop :=
  ∀ {k : ℕ} (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (N : ℕ → ℕ)
    (h : ArrayHypothesis N v α) (M : ℝ → ProbabilityMeasure (Record k)),
    PrefixLimits α v h.2.2.1 N M → ∀ t : ℝ, 0 < t →
    ∀ᵐ y ∂(M t : Measure (Record k)),
      ∀ (j : Fin k) (a c : ℕ+) (b : ℤ),
        y.2.2.2 j (a * c) ((c : ℕ) * b) = y.2.2.2 j a b

/-- The positive record space carries the original limiting laws and the stated
coordinate actions, with the reverse action on the corresponding residue class. -/
def prefixModelStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (N : ℕ → ℕ)
    (h : ArrayHypothesis N v α) (M : ℝ → ProbabilityMeasure (Record k)),
    PrefixLimits α v h.2.2.1 N M →
    ∃ P : PrefixModel (PositiveRecord k),
      (∀ t, (P.M t).map Subtype.val = (M t.val : Measure (Record k))) ∧
      (∀ y, P.u y = time y.val ∧ P.z y = y.val.2.1) ∧
      (∀ y, (P.S y).val = shift y.val ∧ (P.S.symm y).val = shiftBy (-1) y.val) ∧
      (∀ c y, (P.D c y).val = dilate hk α c y.val) ∧
      (∀ c (y : P.phase c), ((P.dilationInverse c).R y).val =
        reverseDilation hk α c y.val.val) ∧
      (let ν := P.toPrefixData.reference
       Measure.map P.S ν ≪ ν ∧ Measure.map P.S.symm ν ≪ ν ∧
         ∀ c : ℕ+, Measure.map (P.D c) ν ≪ ν ∧
           Measure.map (P.dilationInverse c).R (ν.comap Subtype.val) ≪ ν) ∧
      (∀ᵐ y ∂P.toPrefixData.reference,
        (∀ (j : Fin k) (a c : ℕ+) (b : ℤ),
          y.val.2.2.2 j (a * c) ((c : ℕ) * b) = y.val.2.2.2 j a b) ∧
        ∀ (j : Fin k) (c : ℕ+),
          centralReading j (P.D c y).val = centralReading j y.val)

end

end ComplexShiftLimits.Companion.ArrayDivisionSpec
