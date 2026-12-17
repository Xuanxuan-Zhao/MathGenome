import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy

open MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary firstProcessMarginal
  secondProcessMarginal)
open ComplexShiftLimits.EntropySpec

namespace ComplexShiftLimits.ObserverSpec

/-- Recover the kernel path on the observation space. In every stationary joining
of the observation with a zero-entropy path, the recovered time-zero kernel is
the conditional law given the full kernel and observer paths. -/
def stability : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
    ∃ k : Path E → Path (ProbabilityMeasure E), Measurable k ∧
      (∀ᵐ x ∂(μ : Measure (Path (A × E))), k (fun i => (x i).2) = K x) ∧
      ∀ {D : Type*} [MeasurableSpace D] (ν : ProcessLaw (E × D)),
        Stationary ν → firstProcessMarginal ν = secondProcessMarginal μ →
        processEntropy (secondProcessMarginal ν) = 0 →
        let P : Measure (Path (E × D)) := ν
        let κ : Path (E × D) → Path (ProbabilityMeasure E) := fun x => k (fun i => (x i).1)
        let V : Path (E × D) → Path D := fun x i => (x i).2
        IsConditionalLaw P
          (completedField P (MeasurableSpace.comap (fun x => (κ x, V x)) inferInstance))
          (fun x => (x 0).1) (fun x => κ x 0)

end ComplexShiftLimits.ObserverSpec
