import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.CountTightness

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.JointCountsSpec

open MarksSpec

noncomputable section

/-- The joint law of the count and mark observations at all signed sites. -/
def processLaw {r d : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) (b : ℕ → MarkVector d)
    (outside : ℤ → PrimeCountVector r × MarkVector d) :
    ProcessSpec.ProcessLaw (PrimeCountVector r × MarkVector d) :=
  (ProcessSpec.uniformPrefix N).map (shiftedCountMarks N B b outside)

/-- An iid process of pairs whose count vector has law `ρ` and whose mark
vector is an independent centered Gaussian. -/
def limitLaw {r d : ℕ} (ρ : ProbabilityMeasure (PrimeCountVector r))
    (cov : MarkCovariance d) : ProcessSpec.ProcessLaw (PrimeCountVector r × MarkVector d) :=
  ProcessSpec.iid
    ⟨(ρ : Measure (PrimeCountVector r)).prod (markGaussian cov : Measure (MarkVector d)),
      inferInstance⟩

/-- Theorem 8.1: along any sequence with a limiting unshifted count law, the
full process converges in law in the countable product topology. -/
def convergenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : CountData N r) (M : MarkData N d)
    (outside : ℕ → ℤ → PrimeCountVector r × MarkVector d)
    (ρ : ProbabilityMeasure (PrimeCountVector r)),
    ProcessSpec.WeakConverges atTop (fun j => CountTightnessSpec.countLaw (N j) (C.bins j)) ρ →
    ProcessSpec.WeakConverges atTop
      (fun j => processLaw (N j) (C.bins j) (M.marks j) (outside j))
      (limitLaw ρ M.covariance)

/-- Every sequence of cutoffs tending to infinity has a subsequence along which
both the unshifted counts and the joint process have the asserted limits. -/
def subsequenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (C : CountData N r) (M : MarkData N d)
    (outside : ℕ → ℤ → PrimeCountVector r × MarkVector d),
    ∃ (φ : ℕ → ℕ) (ρ : ProbabilityMeasure (PrimeCountVector r)),
      StrictMono φ ∧
      ProcessSpec.WeakConverges atTop
        (fun j => CountTightnessSpec.countLaw (N (φ j)) (C.bins (φ j))) ρ ∧
      ProcessSpec.WeakConverges atTop
        (fun j => processLaw (N (φ j)) (C.bins (φ j)) (M.marks (φ j)) (outside (φ j)))
        (limitLaw ρ M.covariance)

end

end ShiftLimits.JointCountsSpec
