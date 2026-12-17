import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Model
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelSampling

open MeasureTheory
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform)
open scoped BigOperators

namespace ArithmeticShiftLaws.ModelSamplingSpec

noncomputable section

/-- The local sampler uses one independent uniform per site. The product probability
retains the entire background as its first coordinate. -/
def realizationStatement : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E),
    BackgroundSpec.IsAllowedBackground μ → Measurable κ →
    ∃ (D : BackgroundSpec.Site I × UniformDomain → E) (joint : ModelSpec.JointLaw I E),
      Measurable D ∧
      (∀ s, uniform.map (fun r => D (s, r)) = (κ s : Measure E)) ∧
      (joint : Measure (BackgroundSpec.Point I × Path E)) =
        ((μ : Measure (BackgroundSpec.Point I)).prod
          (Measure.infinitePi fun _ : ℤ => uniform)).map
          (fun x => (x.1, fun h => D (BackgroundSpec.expandBackground x.1 h, x.2 h))) ∧
      ModelSpec.isModelJoint μ κ joint

def uniquenessStatement : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint₁ joint₂ : ModelSpec.JointLaw I E),
    ModelSpec.isModelJoint μ κ joint₁ → ModelSpec.isModelJoint μ κ joint₂ → joint₁ = joint₂

/-- The one-site and finite block formulas hold over the completed background field. -/
def conditionalProbabilitiesStatement : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ κ joint →
    let P : Measure (BackgroundSpec.Point I × Path E) := joint
    let G := completedField P (MeasurableSpace.comap Prod.fst inferInstance)
    (∀ h : ℤ, @IsConditionalLaw _ _ Prod.instMeasurableSpace _ P G (fun x => x.2 h)
      (fun x => ModelSpec.siteLaws κ x.1 h)) ∧
    ∀ (J : Finset ℤ) (s : J → Set E), (∀ i, MeasurableSet (s i)) →
      ∀ t : Set (BackgroundSpec.Point I × Path E), MeasurableSet[G] t →
      (∫⁻ x in t, ∏ i : J, (ModelSpec.siteLaws κ x.1 i : Measure E) (s i) ∂P.completion) =
        P.completion (t ∩ {x | ∀ i : J, x.2 i ∈ s i})

def stationarityStatement : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ κ joint →
    joint.map (fun x => (BackgroundSpec.backgroundShift x.1, shift x.2)) = joint ∧
    Stationary (ModelSpec.expandedJointLaw joint) ∧
    Stationary (ModelSpec.observationLaw joint)

def recoveryStatement : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ κ joint →
    RecoveryHypotheses (ModelSpec.expandedJointLaw joint) (fun x h => κ (x h).1)

end

end ArithmeticShiftLaws.ModelSamplingSpec
