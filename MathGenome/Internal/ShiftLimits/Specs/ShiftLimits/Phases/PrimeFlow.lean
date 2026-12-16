import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.FiniteFourier
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ShiftLimits.PrimeFlowSpec

noncomputable section

/-- The finite family of values of the power twist at the selected primes. -/
def curve (P : Finset ℕ) (t : ℝ) : P → Circle :=
  fun p => Phase.twist t (p : ℕ)

/-- Normalized Lebesgue measure on the time interval for a positive cutoff.
At nonpositive cutoffs use time zero. -/
def timeLaw (T : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < T then
    ⟨(ENNReal.ofReal T)⁻¹ • volume.restrict (Ioc 0 T), ⟨by
      simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Real.volume_Ioc, sub_zero]
      exact ENNReal.inv_mul_cancel (by simp [h]) ENNReal.ofReal_ne_top⟩⟩
  else ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩

/-- The law of the prime twist at a uniformly sampled time. -/
def averageLaw (P : Finset ℕ) (T : ℝ) : ProbabilityMeasure (P → Circle) :=
  (timeLaw T).map (curve P)

/-- Product of the normalized circle Haar laws, including the empty product. -/
def torusHaar (P : Finset ℕ) : ProbabilityMeasure (P → Circle) :=
  (Measure.pi (fun _ : P => (ProcessSpec.circleHaar : Measure Circle))).toProbabilityMeasure

abbrev curveType := type_of% curve
abbrev averageLawType := type_of% averageLaw
abbrev torusHaarType := type_of% torusHaar

def frequencyNonzeroStatement : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ (a : P → ℤ), a ≠ 0 → ∑ p : P, (a p : ℝ) * Real.log (p.val : ℝ) ≠ 0

def equidistributionStatement : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ProcessSpec.WeakConverges atTop (averageLaw P) (torusHaar P)

def lateVisitStatement : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ U : Set (P → Circle), IsOpen U → U.Nonempty →
      ∀ A : ℝ, ∃ t > A, curve P t ∈ U

def weightedApproximationStatement : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ (z : P → Circle) (A ε : ℝ), 0 < ε → ∃ t > A,
      ∑ p : P, ‖(curve P t p : ℂ) - (z p : ℂ)‖ / ((p.val : ℝ) - 1) < ε

end

end ShiftLimits.PrimeFlowSpec
