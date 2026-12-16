import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.ShiftEntropy
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.OrbitEntropySpec

noncomputable section

open ProcessSpec EntropySpec

/-- The orbit of a fixed circle law, with the subspace topology of weak convergence. -/
abbrev RotationOrbit (ν : ProbabilityMeasure Circle) :=
  Set.range (fun v : Circle => rotateLaw v ν)

scoped instance (ν : ProbabilityMeasure Circle) : MeasurableSpace (RotationOrbit ν) :=
  borel _

scoped instance (ν : ProbabilityMeasure Circle) : BorelSpace (RotationOrbit ν) :=
  ⟨rfl⟩

/-- Rotation of the fixed law, viewed as a point on its orbit. -/
def orbitRotation (ν : ProbabilityMeasure Circle) (v : Circle) : RotationOrbit ν :=
  ⟨rotateLaw v ν, ⟨v, rfl⟩⟩

/-- The first component of the common path is the orbit-valued process K. The
countably many second components are the circle-valued processes Yʲ. -/
def rotationOrbitEntropyZeroStatement : Prop :=
  ∀ (ν : ProbabilityMeasure Circle)
    (μ : ProcessLaw (RotationOrbit ν × (ℕ → Circle))), Stationary μ →
    Tendsto (fun j : ℕ => processEntropy (μ.map (symbolCoding (fun a => a.2 j))))
      atTop (𝓝 0) →
    (letI := TopologicalSpace.metrizableSpaceMetric (RotationOrbit ν)
     TendstoInMeasure (μ : Measure (Path (RotationOrbit ν × (ℕ → Circle))))
       (fun j x => orbitRotation ν ((x 0).2 j)) atTop (fun x => (x 0).1)) →
    processEntropy (firstProcessMarginal μ) = 0

end

end ShiftLimits.OrbitEntropySpec
