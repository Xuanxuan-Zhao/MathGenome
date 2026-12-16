import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.CountTightness
import Mathlib.MeasureTheory.Constructions.Pi

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.FiniteCountsSpec

open MarksSpec

noncomputable section

/-- The finite joint law of the pairs at the selected signed sites. -/
def finiteLaw {r d : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) (b : ℕ → MarkVector d)
    (outside : ℤ → PrimeCountVector r × MarkVector d) (H : Finset ℤ) :
    ProbabilityMeasure (H → PrimeCountVector r × MarkVector d) :=
  (ProcessSpec.uniformPrefix N).map
    (fun n => ProcessSpec.finiteProjection H (shiftedCountMarks N B b outside n))

/-- Independent copies of the entire one-site pair, with arbitrary dependence
among the coordinates of the count law. -/
def limitLaw {r d : ℕ} (H : Finset ℤ) (ρ : ProbabilityMeasure (PrimeCountVector r))
    (cov : MarkCovariance d) :
    ProbabilityMeasure (H → PrimeCountVector r × MarkVector d) :=
  ⟨Measure.pi (fun _ : H => (ρ : Measure (PrimeCountVector r)).prod
    (markGaussian cov : Measure (MarkVector d))), inferInstance⟩

/-- Finite-dimensional convergence on any sequence of cutoffs with a
convergent unshifted count law. The observations outside the sampling
interval can be chosen arbitrarily at each cutoff. -/
def convergenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : CountData N r) (M : MarkData N d)
    (outside : ℕ → ℤ → PrimeCountVector r × MarkVector d)
    (ρ : ProbabilityMeasure (PrimeCountVector r)),
    ProcessSpec.WeakConverges atTop (fun j => CountTightnessSpec.countLaw (N j) (C.bins j)) ρ →
    ∀ H : Finset ℤ,
      ProcessSpec.WeakConverges atTop
        (fun j => finiteLaw (N j) (C.bins j) (M.marks j) (outside j) H)
        (limitLaw H ρ M.covariance)

end

end ShiftLimits.FiniteCountsSpec
