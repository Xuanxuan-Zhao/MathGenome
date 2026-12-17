import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundProjection
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ModelSampling

open MeasureTheory Function ComplexShiftLimits.EntropySpec
open scoped ComplexConjugate

namespace ArithmeticShiftLaws.ErgodicProjectionSpec

noncomputable section

abbrev InvariantData {I : Type*} (P : Measure (BackgroundSpec.Point I)) :=
  ℝ × (InvariantDataSpec.InvariantMonomial P → Circle)

def residueInvariantData {I : Type*} (P : Measure (BackgroundSpec.Point I))
    (x : BackgroundSpec.Point I) : ResidueSpecs.profiniteIntValue × InvariantData P :=
  (x.1, InvariantDataSpec.invariantData P x)

abbrev residueInvariantDataType := type_of% @residueInvariantData

@[instance_reducible]
def residueInvariantField {I : Type*} (P : Measure (BackgroundSpec.Point I)) :
    MeasurableSpace (BackgroundSpec.Point I) :=
  MeasurableSpace.comap (residueInvariantData P) inferInstance

abbrev residueInvariantFieldType := type_of% @residueInvariantField

/-- Orthogonality of the noninvariant phase tests, on the background and in the joining. -/
def noninvariantTestsStatement : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ κ joint →
    ConditionalLawSpec.isErgodicValue (ModelSpec.observationLaw joint) →
    ∀ (b : ℝ → ℂ) (k : ℤ) (q : ℕ+) (a : InvariantDataSpec.MonomialExponents I),
      Measurable b → (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) →
      ¬ (InvariantDataSpec.pathMonomial a ∘ BackgroundSpec.backgroundShift =ᵐ[
        (μ : Measure (BackgroundSpec.Point I))] InvariantDataSpec.pathMonomial a) →
      let P := (μ : Measure (BackgroundSpec.Point I))
      let Q := (joint : Measure (BackgroundSpec.Point I × ShiftLawSpec.Path E))
      let g := BackgroundProjectionSpec.backgroundTest b k q a
      (P[g | residueInvariantField P] =ᵐ[P] 0) ∧
        ∀ f : ShiftLawSpec.Path E → ℂ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
          (∫ x, f x.2 * conj (g x.1) ∂Q) = 0

/-- Conditional expectation is taken using the generating fields, which give the same
almost-everywhere projections as their completions. -/
def projectionStatement : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ κ joint →
    ConditionalLawSpec.isErgodicValue (ModelSpec.observationLaw joint) →
    ∀ f : ShiftLawSpec.Path E → ℂ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      let P := (μ : Measure (BackgroundSpec.Point I))
      let Q := (joint : Measure (BackgroundSpec.Point I × ShiftLawSpec.Path E))
      let G := MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (BackgroundSpec.Point I))
      let D := MeasurableSpace.comap Prod.fst (residueInvariantField P)
      Q[f ∘ Prod.snd | G] =ᵐ[Q] Q[f ∘ Prod.snd | D]

/-- The descended local kernel uses the same function at all sites. Finite blocks still
have the product of these laws as their conditional law given the smaller field. -/
def kernelDescentStatement : Prop :=
  ∀ {I E : Type*} [Countable I] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : BackgroundSpec.Law I) (κ : BackgroundSpec.Site I → ProbabilityMeasure E)
    (joint : ModelSpec.JointLaw I E), ModelSpec.isModelJoint μ κ joint →
    ConditionalLawSpec.isErgodicValue (ModelSpec.observationLaw joint) →
    let P := (μ : Measure (BackgroundSpec.Point I))
    let Q := (joint : Measure (BackgroundSpec.Point I × ShiftLawSpec.Path E))
    let D := completedField Q (MeasurableSpace.comap Prod.fst (residueInvariantField P))
    ∃ k' : ResidueSpecs.profiniteIntValue × InvariantData P → ProbabilityMeasure E,
      Measurable k' ∧
      (∀ᵐ x ∂P, ∀ h : ℤ, ModelSpec.siteLaws κ x h =
        k' (ResidueSpecs.translateValue h x.1, InvariantDataSpec.invariantData P x)) ∧
      ∀ J : Finset ℤ,
        @IsConditionalLaw _ _ Prod.instMeasurableSpace _ Q D (fun x (h : J) => x.2 h)
          (finiteKernelProduct (fun x h =>
            k' (ResidueSpecs.translateValue h x.1.1, InvariantDataSpec.invariantData P x.1)) J)

end

end ArithmeticShiftLaws.ErgodicProjectionSpec
