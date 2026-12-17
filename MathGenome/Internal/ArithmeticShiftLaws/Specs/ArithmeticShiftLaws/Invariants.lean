import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundProjection
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BlockProjection
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ModelSampling
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ErgodicComponents

open Function MeasureTheory ProbabilityTheory ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ErgodicComponents.Specs (GeneratesInvariant)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

namespace ArithmeticShiftLaws.InvariantsSpec

noncomputable section

abbrev JointSpace (I E : Type*) := BackgroundSpec.Point I × Path E

def jointShift {I E : Type*} : JointSpace I E → JointSpace I E :=
  Prod.map BackgroundSpec.backgroundShift shift

abbrev Data {I : Type*} (μ : BackgroundSpec.Law I) :=
  ℝ × (InvariantDataSpec.InvariantMonomial (μ : Measure (BackgroundSpec.Point I)) → Circle)

def jointData {I E : Type*} (μ : BackgroundSpec.Law I) : JointSpace I E → Data μ :=
  InvariantDataSpec.invariantData μ.toMeasure ∘ Prod.fst

@[instance_reducible]
def jointField {I E : Type*} [MeasurableSpace E]
    (μ : BackgroundSpec.Law I) (P : Measure (JointSpace I E)) :
    MeasurableSpace (JointSpace I E) :=
  completedField P (MeasurableSpace.comap (jointData μ) inferInstance)

def jointInvariantInformation : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ k joint →
    let P := joint.toMeasure
    completedField P (InvariantDataSpec.invariantField P jointShift) = jointField μ P

abbrev backgroundProjectionRule.{u} : Prop := BackgroundProjectionSpec.backgroundConditionalExpectation.{u}

def decomposition : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ k joint →
    let P := joint.toMeasure
    let v := jointData (E := E) μ
    let ρ := P.map v
    let X := (Prod.snd : JointSpace I E → Path E)
    ∃ C : Kernel (Data μ) (JointSpace I E), IsMarkovKernel C ∧
      GeneratesInvariant P jointShift v ∧ Disintegrates P v id C ∧
      (∀ᵐ d ∂ρ, Ergodic jointShift (C d)) ∧
      (∀ᵐ d ∂ρ, C d (v ⁻¹' {d}) = 1) ∧
      Disintegrates P v X (C.map X) ∧
      (∀ᵐ d ∂ρ, Ergodic shift ((C.map X) d)) ∧
      (ρ.map (fun d => (C.map X) d)).join = (ModelSpec.observationLaw joint).toMeasure

def cylinder {E : Type*} (J : Finset ℤ) (f : ℤ → E → ℂ) (x : Path E) : ℂ :=
  ∏ i ∈ J, f i (x i)

def kernelCylinder {I E : Type*} [MeasurableSpace E]
    (k : BackgroundSpec.Site I → ProbabilityMeasure E) (J : Finset ℤ)
    (f : ℤ → E → ℂ) (x : JointSpace I E) : ℂ :=
  ∏ i ∈ J, ∫ y, f i y ∂(ModelSpec.siteLaws k x.1 i).toMeasure

def cylinderProjection : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ k joint →
    ∀ (J : Finset ℤ) (f : ℤ → E → ℂ), (∀ i ∈ J, Measurable (f i)) →
      (∀ i ∈ J, ∃ C : ℝ, ∀ y, ‖f i y‖ ≤ C) →
      let P := joint.toMeasure
      P[cylinder J f ∘ Prod.snd | jointField μ P ⊓ inferInstance] =ᵐ[P]
        P[kernelCylinder k J f | jointField μ P ⊓ inferInstance]

def ConstantKernelProjection {I E : Type*} [MeasurableSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E) (J : Finset ℤ) (f : ℤ → E → ℂ) : Prop :=
  let P := joint.toMeasure
  ∃ c : ℂ, P[kernelCylinder k J f | jointField μ P ⊓ inferInstance] =ᵐ[P] const _ c

def ergodicityCriterion : Prop :=
  ∀ {I E : Type*} [Countable I] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ k joint →
    (Ergodic shift (ModelSpec.observationLaw joint).toMeasure ↔
      ∀ (J : Finset ℤ) (f : ℤ → E → ℂ),
        (∀ i ∈ J, Continuous (f i)) → (∀ i ∈ J, ∃ C : ℝ, ∀ y, ‖f i y‖ ≤ C) →
        ConstantKernelProjection μ k joint J f)

/-- All finite products from one fixed countable algebra determine probability laws
on the observed path space. -/
def DeterminesPaths {E : Type*} [MeasurableSpace E] (A : Subalgebra ℚ (E → ℂ)) : Prop :=
  ∀ (ν η : ProbabilityMeasure (Path E)),
    (∀ (J : Finset ℤ) (f : ℤ → A),
      (∫ x, cylinder J (fun i => (f i : E → ℂ)) x ∂ν.toMeasure) =
        ∫ x, cylinder J (fun i => (f i : E → ℂ)) x ∂η.toMeasure) → ν = η

def countableCriterion : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E] [StandardBorelSpace E],
    ∃ A : Subalgebra ℚ (E → ℂ), Countable A ∧
      (∀ f : A, Continuous (f : E → ℂ) ∧ ∃ C : ℝ, ∀ y, ‖(f : E → ℂ) y‖ ≤ C) ∧
      DeterminesPaths A ∧
      ∀ {I : Type*} [Countable I]
        (μ : BackgroundSpec.Law I) (k : BackgroundSpec.Site I → ProbabilityMeasure E)
        (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ k joint →
        (Ergodic shift (ModelSpec.observationLaw joint).toMeasure ↔
          ∀ (J : Finset ℤ) (f : ℤ → A),
            ConstantKernelProjection μ k joint J (fun i => (f i : E → ℂ)))

end

end ArithmeticShiftLaws.InvariantsSpec
