import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import Mathlib.Probability.Kernel.CondDistrib

open Set MeasureTheory ProbabilityTheory

namespace ShiftLimits.OrbitSectionSpec

noncomputable section

/-- All rotations of a fixed circle law, with the subspace topology of weak convergence. -/
def RotationOrbit (ν : ProbabilityMeasure Circle) :=
  ↥(range fun v : Circle => ProcessSpec.rotateLaw v ν)

instance (ν : ProbabilityMeasure Circle) : TopologicalSpace (RotationOrbit ν) :=
  inferInstanceAs (TopologicalSpace ↥(range fun v : Circle => ProcessSpec.rotateLaw v ν))

instance (ν : ProbabilityMeasure Circle) : MeasurableSpace (RotationOrbit ν) := borel _

instance (ν : ProbabilityMeasure Circle) : BorelSpace (RotationOrbit ν) := ⟨rfl⟩

/-- The probability law represented by a point of the orbit. -/
def orbitLaw {ν : ProbabilityMeasure Circle} (κ : RotationOrbit ν) :
    ProbabilityMeasure Circle := (show ↥(range fun v : Circle => ProcessSpec.rotateLaw v ν) from κ).val

/-- The first angle in turns that rotates the base law to the given orbit point. -/
def orbitAngle (ν : ProbabilityMeasure Circle) (κ : RotationOrbit ν) : ℝ :=
  sInf {t ∈ Icc (0 : ℝ) 1 | ProcessSpec.rotateLaw (ProcessSpec.circleExp t) ν = orbitLaw κ}

/-- The representative phase associated with the first angle. -/
def orbitSection (ν : ProbabilityMeasure Circle) (κ : RotationOrbit ν) : Circle :=
  ProcessSpec.circleExp (orbitAngle ν κ)

def orbitAngleLeastStatement : Prop :=
  ∀ (ν : ProbabilityMeasure Circle) (κ : RotationOrbit ν),
    IsLeast {t ∈ Icc (0 : ℝ) 1 | ProcessSpec.rotateLaw (ProcessSpec.circleExp t) ν = orbitLaw κ}
      (orbitAngle ν κ)

def orbitSectionMeasurableStatement : Prop :=
  ∀ ν : ProbabilityMeasure Circle, Measurable (orbitSection ν)

def orbitSectionRightInverseStatement : Prop :=
  ∀ (ν : ProbabilityMeasure Circle) (κ : RotationOrbit ν),
    ProcessSpec.rotateLaw (orbitSection ν κ) ν = orbitLaw κ

/-- A one-site residual has the base law when the conditional law given the orbit point
equals the law represented by that orbit point. Inversion on the circle is conjugation. -/
def residualLawStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (ν : ProbabilityMeasure Circle) (X : Ω → Circle) (K : Ω → RotationOrbit ν),
    AEMeasurable X (μ : Measure Ω) → AEMeasurable K (μ : Measure Ω) →
    (∀ᵐ ω ∂(μ : Measure Ω), condDistrib X K (μ : Measure Ω) (K ω) =
      (orbitLaw (K ω) : Measure Circle)) →
    μ.map (fun ω => X ω * (orbitSection ν (K ω))⁻¹) = ν

set_option linter.checkUnivs false

abbrev RotationOrbitType := type_of% @RotationOrbit
abbrev orbitLawType := type_of% @orbitLaw
abbrev orbitAngleType := type_of% @orbitAngle
abbrev orbitSectionType := type_of% @orbitSection

end

end ShiftLimits.OrbitSectionSpec
