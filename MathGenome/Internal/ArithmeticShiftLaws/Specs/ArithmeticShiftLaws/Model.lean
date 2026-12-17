import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Background
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConditionalLaw

open MeasureTheory
open ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.ModelSpec

noncomputable section

universe u v

/-- The joint law retains the background tuple and the entire observed path. -/
abbrev JointLaw (I E : Type*) [MeasurableSpace E] :=
  ProbabilityMeasure (BackgroundSpec.Point I × Path E)

/-- The same local kernel is used at every site, evaluated at the translated residue,
the common position and the frequency vector at that site. -/
def siteLaws {I E : Type*} [MeasurableSpace E]
    (κ : BackgroundSpec.Site I → ProbabilityMeasure E) (b : BackgroundSpec.Point I) :
    Path (ProbabilityMeasure E) :=
  fun h => κ (BackgroundSpec.expandBackground b h)

/-- Conditional independence of all finite sets of sites over the completed field of the
retained parameter. The alphabet is the entire one-site output. -/
def hasSamplingProducts {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (joint : ProbabilityMeasure (B × Path E)) (K : B → Path (ProbabilityMeasure E)) : Prop :=
  let P : Measure (B × Path E) := joint
  let G := completedField P (MeasurableSpace.comap Prod.fst inferInstance)
  ∀ J : Finset ℤ, @IsConditionalLaw (B × Path E) (J → E)
    Prod.instMeasurableSpace MeasurableSpace.pi P G (fun x (h : J) => x.2 h)
    (finiteKernelProduct (K ∘ Prod.fst) J)

/-- A joint model law for the specified background and local kernel. -/
def isModelJoint {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : JointLaw I E) : Prop :=
  BackgroundSpec.IsAllowedBackground μ ∧ Measurable κ ∧ joint.map Prod.fst = μ ∧
    hasSamplingProducts joint (siteLaws κ)

/-- The observed law is the path marginal, even when the observation does not recover
the background tuple. -/
def observationLaw {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (joint : ProbabilityMeasure (B × Path E)) : ProcessLaw E :=
  joint.map Prod.snd

/-- The same joint law in the space of paths of pairs, with the background at each site
recorded as its translated residue, position and frequency vector. -/
def expandedJointLaw {I E : Type*} [MeasurableSpace E] (joint : JointLaw I E) :
    ProcessLaw (BackgroundSpec.Site I × E) :=
  joint.map (fun x h => (BackgroundSpec.expandBackground x.1 h, x.2 h))

/-- Membership in the model uses some finite or countable frequency list and a single kernel. -/
def isModelLaw {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
    (law : ProcessLaw E) : Prop :=
  ∃ (I : Type v) (_ : Countable I) (μ : BackgroundSpec.Law I)
    (κ : BackgroundSpec.Site I → ProbabilityMeasure E) (joint : JointLaw I E),
    isModelJoint μ κ joint ∧ observationLaw joint = law

/-- A residue kernel can be used at a site of any background. -/
def residueKernel {I E : Type*} [MeasurableSpace E]
    (k : ResidueSpecs.profiniteIntValue → ProbabilityMeasure E) :
    BackgroundSpec.Site I → ProbabilityMeasure E :=
  fun s => k s.1

/-- The residue-only joint law has Haar residue marginal and products of the local
laws k(Z+h), conditional on Z. -/
def isResidueModelJoint {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (k : ResidueSpecs.profiniteIntValue → ProbabilityMeasure E)
    (joint : ProbabilityMeasure (ResidueSpecs.profiniteIntValue × Path E)) : Prop :=
  Measurable k ∧ (joint.map Prod.fst : Measure ResidueSpecs.profiniteIntValue) =
    ResidueSpecs.haarValue ∧
    hasSamplingProducts joint (fun z h => k (ResidueSpecs.translateValue h z))

def isResidueModelLaw {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (law : ProcessLaw E) : Prop :=
  ∃ k joint, isResidueModelJoint k joint ∧ observationLaw joint = law

section BindingTypes

set_option linter.checkUnivs false

abbrev jointLawType := type_of% @JointLaw
abbrev siteLawsType := type_of% @siteLaws
abbrev hasSamplingProductsType := type_of% @hasSamplingProducts
abbrev isModelJointType := type_of% @isModelJoint
abbrev observationLawType := type_of% @observationLaw
abbrev expandedJointLawType := type_of% @expandedJointLaw
abbrev isModelLawType := type_of% @isModelLaw
abbrev residueKernelType := type_of% @residueKernel
abbrev isResidueModelJointType := type_of% @isResidueModelJoint
abbrev isResidueModelLawType := type_of% @isResidueModelLaw

end BindingTypes

/-- Measurability of a probability kernel is measurability of every Borel evaluation. -/
def measurableKernelIffStatement : Prop :=
  ∀ {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (κ : B → ProbabilityMeasure E),
    Measurable κ ↔ ∀ s : Set E, MeasurableSet s → Measurable (fun b => (κ b : Measure E) s)

def expandedJointMarginalsStatement : Prop :=
  ∀ {I E : Type*} [MeasurableSpace E] (joint : JointLaw I E),
    firstProcessMarginal (expandedJointLaw joint) =
      BackgroundSpec.expandedBackgroundLaw (joint.map Prod.fst) ∧
    secondProcessMarginal (expandedJointLaw joint) = observationLaw joint

end

end ArithmeticShiftLaws.ModelSpec
