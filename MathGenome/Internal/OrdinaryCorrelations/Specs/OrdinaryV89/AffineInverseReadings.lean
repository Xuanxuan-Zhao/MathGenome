import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecords
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivision
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open Filter MeasureTheory Set
open scoped Topology

namespace OrdinaryV89.AffineInverseReadingsSpec

open AffineRecords

/-- Weak convergence at the given cutoff, expressed by the continuous real tests
on the compact record space. Finite prefixes are probability laws eventually. -/
def WeakPrefixLimit {k : ℕ} (v : Factors k) (N : ℕ → ℝ) (t : ℝ)
    (M : ProbabilityMeasure (Record k)) : Prop :=
  ∀ f : Record k → ℝ, Continuous f →
    Tendsto (fun l => ∫ y, f y ∂finiteLaw v (N l) t) atTop
      (𝓝 (∫ y, f y ∂(M : Measure (Record k))))

/-- All readings and all simultaneous scalings on the same conull set. -/
def aeReadingsStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℝ) (t : ℝ)
    (M : ProbabilityMeasure (Record k)),
    0 < t → Tendsto N atTop atTop → WeakPrefixLimit v N t M →
    ∀ᵐ y ∂(M : Measure (Record k)),
      (∀ (j : Fin k) (a : ℕ+) (b : ℤ), ‖(y.2.2.2 j a b : ℂ)‖ = 1) ∧
      (∀ (j : Fin k) (a c : ℕ+) (b : ℤ),
        y.2.2.2 j (a * c) ((c : ℕ) * b) = y.2.2.2 j a b)

def aeCentralReadingDilationStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℝ) (t : ℝ)
    (M : ProbabilityMeasure (Record k)),
    0 < t → Tendsto N atTop atTop → WeakPrefixLimit v N t M →
    ∀ᵐ y ∂(M : Measure (Record k)),
      ∀ (j : Fin k) (c : ℕ+), centralReading j (dilate v c y) = centralReading j y

def divisibilityLocus {k : ℕ} (c : ℕ+) : Set (Record k) :=
  letI : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  {y | y.2.1 ∈ ApDivisionSpec.zeroClass (c : ℕ)}

def dilateMemDivisibilityStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (c : ℕ+) (y : Record k),
    dilate v c y ∈ divisibilityLocus c

/-- In particular the inverse candidate is Borel measurable on the divisibility locus. -/
def reverseDilationRegularityStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (c : ℕ+),
    let R := fun y : divisibilityLocus (k := k) c => reverseDilation v c y.val
    Continuous R ∧ Measurable R

def aeReverseDilationStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℝ) (t : ℝ)
    (M : ProbabilityMeasure (Record k)),
    0 < t → Tendsto N atTop atTop → WeakPrefixLimit v N t M →
    ∀ᵐ y ∂(M : Measure (Record k)),
      ∀ c : ℕ+, reverseDilation v c (dilate v c y) = y

end OrdinaryV89.AffineInverseReadingsSpec
