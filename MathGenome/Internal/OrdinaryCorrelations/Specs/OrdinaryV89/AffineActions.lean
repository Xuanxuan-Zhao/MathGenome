import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecords
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OrdinaryV89.AffineActionsSpec

open AffineRecords

/-- Weak limits of the real-cutoff finite laws along one sequence of prefixes. -/
def HasPrefixLimits {k : ℕ} (v : Factors k) (N : ℕ → ℝ)
    (M : ℝ → ProbabilityMeasure (Record k)) : Prop :=
  (∀ l, 0 < N l) ∧ Tendsto N atTop atTop ∧
  ∀ t : ℝ, 0 < t → ∀ f : Record k → ℝ, Continuous f →
    Tendsto (fun l => ∫ y, f y ∂finiteLaw v (N l) t) atTop
      (𝓝 (∫ y, f y ∂(M t : Measure (Record k))))

/-- The divisibility class in the record space. -/
def divisible {k : ℕ} (c : ℕ+) : Set (Record k) :=
  letI : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  {y | ProfiniteInt.Divides (c : ℕ) y.2.1}

def shiftCoordinatesStatement : Prop :=
  ∀ k : ℕ,
    Function.LeftInverse (shiftBy (-1) : Record k → Record k) shift ∧
    Function.RightInverse (shiftBy (-1) : Record k → Record k) shift ∧
    ∀ y : Record k, (shift y).1 = y.1 ∧ time (shift y) = time y ∧
      (shift y).2.1 = y.2.1 + 1 ∧ (shift y).2.2.1 = y.2.2.1

def dilationCoordinatesStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k),
    dilate v 1 = id ∧
    (∀ c d : ℕ+, dilate v c ∘ dilate v d = dilate v (c * d)) ∧
    (∀ c : ℕ+, dilate v c ∘ shift = shift^[(c : ℕ)] ∘ dilate v c) ∧
    ∀ c : ℕ+, ∀ y : Record k, y ∈ positiveTime →
      dilate v c y ∈ positiveTime ∧ time (dilate v c y) = (c : ℝ) * time y ∧
      (dilate v c y).2.1 = (c : ℕ) * y.2.1

def continuousActionsStatement : Prop :=
  (∀ (k : ℕ) (i : ℤ), Continuous (shiftBy i : Record k → Record k)) ∧
    ∀ {k : ℕ} (v : Factors k) (c : ℕ+), Continuous (dilate v c)

def shiftPreservesStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℝ) (M : ℝ → ProbabilityMeasure (Record k)),
    HasPrefixLimits v N M →
    ∀ t : ℝ, 0 < t → Measure.map shift (M t : Measure (Record k)) = M t

/-- The Haar residue marginal suffices for normalizing the conditioned law.
In particular it follows by projection from the independent joint marginal. -/
def dilationLawStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℝ) (M : ℝ → ProbabilityMeasure (Record k)),
    HasPrefixLimits v N M →
    (∀ t : ℝ, 0 < t →
      Measure.map (fun y : Record k => y.2.1) (M t : Measure (Record k)) =
        ProfiniteInt.haar) →
    ∀ (t : ℝ) (c : ℕ+), 0 < t →
      Measure.map (dilate v c) (M t : Measure (Record k)) =
        (c : ℝ≥0∞) • (M ((c : ℝ) * t) : Measure (Record k)).restrict (divisible c)

def dilationConditionedStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℝ) (M : ℝ → ProbabilityMeasure (Record k)),
    HasPrefixLimits v N M →
    (∀ t : ℝ, 0 < t →
      Measure.map (fun y : Record k => y.2.1) (M t : Measure (Record k)) =
        ProfiniteInt.haar) →
    ∀ (t : ℝ) (c : ℕ+), 0 < t →
      Measure.map (dilate v c) (M t : Measure (Record k)) =
        ProbabilityTheory.cond (M ((c : ℝ) * t) : Measure (Record k)) (divisible c)

end OrdinaryV89.AffineActionsSpec
