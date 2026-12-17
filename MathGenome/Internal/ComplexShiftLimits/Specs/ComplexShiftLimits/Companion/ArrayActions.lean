import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayRecords

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace ComplexShiftLimits.Companion.ArrayActionsSpec

open OrdinaryV89 (ArithmeticSequence OneBounded)
open OrdinaryV89.AffineRecords (Record Phases positiveTime time)
open OrdinaryV89.AffineActionsSpec (divisible)
open ArrayRecordsSpec (PrefixLimits shift shiftBy dilate sample)

def continuousActionsStatement : Prop :=
  (∀ (k : ℕ) (i : ℤ), Continuous (shiftBy (k := k) i)) ∧
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase) (c : ℕ+),
    Continuous (dilate hk α c)

def shiftCoordinatesStatement : Prop :=
  ∀ k : ℕ,
    Function.LeftInverse (shiftBy (k := k) (-1)) shift ∧
    Function.RightInverse (shiftBy (k := k) (-1)) shift ∧
    ∀ (i : ℤ) (y : Record k),
      (shiftBy i y).1 = y.1 ∧ time (shiftBy i y) = time y ∧
      (shiftBy i y).2.1 = y.2.1 + (i : OrdinaryV89.ProfiniteInt) ∧
      (shiftBy i y).2.2.1 = y.2.2.1 ∧
      ∀ j a b, (shiftBy i y).2.2.2 j a b = y.2.2.2 j a (b + (a : ℕ) * i)

def dilationCoordinatesStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase),
    dilate hk α 1 = id ∧
    (∀ c d : ℕ+, dilate hk α c ∘ dilate hk α d = dilate hk α (c * d)) ∧
    (∀ c : ℕ+, dilate hk α c ∘ shift = shift^[(c : ℕ)] ∘ dilate hk α c) ∧
    ∀ (c : ℕ+) (y : Record k), y ∈ positiveTime →
      dilate hk α c y ∈ positiveTime ∧ time (dilate hk α c y) = (c : ℝ) * time y ∧
      (dilate hk α c y).2.1 = (c : ℕ) * y.2.1 ∧
      (∀ j, ((dilate hk α c y).2.2.1 j : ℂ) =
        conj (α j (c : ℕ) : ℂ) * (y.2.2.1 j : ℂ)) ∧
      ∀ j a b, (dilate hk α c y).2.2.2 j a b = y.2.2.2 j (a * c) b

def dilateSampleStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    (c : ℕ+) {N : ℝ}, 0 < N → ∀ (n : ℕ) (ζ : Phases k),
      dilate hk α c (sample α v hv N n ζ) =
        sample α v hv N ((c : ℕ) * n) (fun j => (α j (c : ℕ))⁻¹ * ζ j)

def shiftPreservesStatement : Prop :=
  ∀ {k : ℕ} (α : Fin k → ShiftSpec.Phase) (v : ℕ → Fin k → ArithmeticSequence)
    (hv : ∀ l j, OneBounded (v l j)) (N : ℕ → ℕ)
    (M : ℝ → ProbabilityMeasure (Record k)),
    (∀ l, 0 < N l) → Tendsto N atTop atTop → PrefixLimits α v hv N M →
    ∀ t : ℝ, 0 < t →
      Measure.map shift (M t : Measure (Record k)) = M t ∧
      Measure.map (shiftBy (-1)) (M t : Measure (Record k)) = M t

def dilationLawStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (hv : ∀ l j, OneBounded (v l j))
    (N : ℕ → ℕ) (M : ℝ → ProbabilityMeasure (Record k)),
    (∀ l, 0 < N l) → Tendsto N atTop atTop → PrefixLimits α v hv N M →
    ∀ (t : ℝ) (c : ℕ+), 0 < t →
      Measure.map (dilate hk α c) (M t : Measure (Record k)) =
        (c : ℝ≥0∞) • (M ((c : ℝ) * t) : Measure (Record k)).restrict (divisible c)

def dilationConditionedStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (hv : ∀ l j, OneBounded (v l j))
    (N : ℕ → ℕ) (M : ℝ → ProbabilityMeasure (Record k)),
    (∀ l, 0 < N l) → Tendsto N atTop atTop → PrefixLimits α v hv N M →
    ∀ (t : ℝ) (c : ℕ+), 0 < t →
      Measure.map (dilate hk α c) (M t : Measure (Record k)) =
        ProbabilityTheory.cond (M ((c : ℝ) * t) : Measure (Record k)) (divisible c)

end ComplexShiftLimits.Companion.ArrayActionsSpec
