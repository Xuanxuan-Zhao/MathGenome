import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Model
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MixingCriterion

open MeasureTheory ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open scoped ENNReal

namespace ArithmeticShiftLaws.IntrinsicESpec

/-- The model's kernel path is intrinsic to the observations, including on the
original joint law of the retained background and the observed path. -/
def intrinsicInformationStatement.{u, v} : Prop :=
  ∀ {E : Type u} {I : Type v} [MeasurableSpace E] [StandardBorelSpace E] [Countable I]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ κ joint →
    let Q : Measure (Path E) := ModelSpec.observationLaw joint
    let P : Measure (BackgroundSpec.Point I × Path E) := joint
    let X : BackgroundSpec.Point I × Path E → Path E := Prod.snd
    let K : BackgroundSpec.Point I × Path E → Path (ProbabilityMeasure E) :=
      ModelSpec.siteLaws κ ∘ Prod.fst
    ∃ k : Path E → Path (ProbabilityMeasure E),
      K =ᵐ[P] k ∘ X ∧
      KernelFieldsSpecs.ObservedKernel (ModelSpec.observationLaw joint) k ∧
      (∀ l : Path E → Path (ProbabilityMeasure E),
        (∀ j : ℤ, IsConditionalLaw Q (observedField Q id {i | i < j})
          (fun x => x j) (fun x => l x j)) →
        k =ᵐ[Q] l) ∧
      kernelField P K = remotePast P X ∧
      kernelField P K = remoteFuture P X ∧
      kernelField P K = twoSidedTail P X ∧
      (∀ j : ℤ, IsConditionalLaw P (observedField P X {i | i < j})
        (fun x => X x j) (fun x => K x j)) ∧
      processEntropy (ModelSpec.observationLaw joint) =
        ∫⁻ x, atomicEntropy (K x 0) ∂P.completion

/-- The ergodic laws in the model are exactly the residue sampling laws. -/
def ergodicLawsStatement.{u, v} : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (law : ProcessLaw E),
    (ModelSpec.isModelLaw.{u, v} law ∧ ConditionalLawSpec.isErgodicValue law) ↔
      ModelSpec.isResidueModelLaw law

/-- Total ergodicity, weak mixing and iid sites are equivalent for ergodic model laws. -/
def ergodicEquivalencesStatement.{u, v} : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (law : ProcessLaw E),
    ModelSpec.isModelLaw.{u, v} law → ConditionalLawSpec.isErgodicValue law →
    (ConditionalLawSpec.isTotallyErgodicValue law ↔ ConditionalLawSpec.isWeaklyMixingValue law) ∧
    (ConditionalLawSpec.isWeaklyMixingValue law ↔ ∃ ν : ProbabilityMeasure E, law = iid ν)

end ArithmeticShiftLaws.IntrinsicESpec
