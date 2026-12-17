import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy

open MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw)
open ComplexShiftLimits.EntropySpec

namespace ComplexShiftLimits.RecoverPinsker.Specs

/-- The completed field of the conditional one-site laws is the largest invariant
zero-entropy field within the observations of the stationary joint path. -/
def Pinsker : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
      IsPinskerField μ
        (MeasurableSpace.comap (fun (x : Path (A × E)) i => (x i).2)
          (inferInstance : MeasurableSpace (Path E)))
        (kernelField (μ : Measure (Path (A × E))) K)

end ComplexShiftLimits.RecoverPinsker.Specs
