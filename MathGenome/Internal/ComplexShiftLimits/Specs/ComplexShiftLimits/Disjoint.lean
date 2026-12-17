import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy

open MeasureTheory
open ShiftLimits.ProcessSpec (IsStationaryJoining₂ iid)

namespace ComplexShiftLimits.DisjointSpec

open ShiftSpec (Path ProcessLaw)

/-- In a stationary joining, the iid path and the zero-entropy path have product law. -/
def iidZeroEntropyJoiningStatement : Prop :=
  ∀ {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw (E × F)) (ν : ProbabilityMeasure E) (ρ : ProcessLaw F),
    IsStationaryJoining₂ μ (iid ν) ρ → EntropySpec.processEntropy ρ = 0 →
      (μ : Measure (Path (E × F))).map
        (fun x => ((fun i => (x i).1), (fun i => (x i).2))) =
        ((iid ν : ProcessLaw E) : Measure (Path E)).prod (ρ : Measure (Path F))

end ComplexShiftLimits.DisjointSpec
