import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RecoveryBridge
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Projections
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AtomicEntropy

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.KernelFieldsSpecs

abbrev JointRecovery.{u, v} := ComplexShiftLimits.RecoverySpec.Recovery.{u, v}

abbrev AtomicEntropyValues.{u} := ComplexShiftLimits.AtomicEntropySpec.ShannonAtoms.{u}

/-- Properties of a recovered kernel on the canonical observed path space. -/
def ObservedKernel {E : Type*} [MeasurableSpace E] (ν : ProcessLaw E)
    (k : Path E → Path (ProbabilityMeasure E)) : Prop :=
  let Q : Measure (Path E) := ν
  (∀ j : ℤ, Measurable[MeasurableSpace.comap
    (fun (x : Path E) (i : {i : ℤ | i < j}) => x i) inferInstance] (fun x => k x j)) ∧
  kernelField Q k = remotePast Q id ∧
  kernelField Q k = remoteFuture Q id ∧
  kernelField Q k = twoSidedTail Q id ∧
  IsPinskerField ν inferInstance (kernelField Q k) ∧
  (∀ j : ℤ, IsConditionalLaw Q (observedField Q id {i | i < j}) (fun x => x j)
    (fun x => k x j)) ∧
  (∀ J : Finset ℤ, IsConditionalLaw Q (observedField Q id (↑J : Set ℤ)ᶜ)
    (fun x (i : J) => x i) (finiteKernelProduct k J)) ∧
  (∀ (J : Finset ℤ) (hJ : J.Nonempty),
    IsConditionalLaw Q (observedField Q id {i | i < J.min' hJ})
      (fun x (i : J) => x i) (finiteKernelProduct k J)) ∧
  processEntropy ν = ∫⁻ x, atomicEntropy (k x 0) ∂Q

def ObservedRecovery : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
    let X : Path (A × E) → Path E := fun x i => (x i).2
    ∃ k : Path E → Path (ProbabilityMeasure E),
      (K =ᵐ[(μ : Measure (Path (A × E)))] k ∘ X) ∧
      ObservedKernel (secondProcessMarginal μ) k

/-- Recovery for any realization of the stationary joining, with the completed
fields and the conditional laws on that realization as well. -/
def RealizedRecovery : Prop :=
  ∀ {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (p : ProbabilityMeasure Ω) (B : Ω → Path A) (X : Ω → Path E),
    Measurable B → Measurable X →
    Stationary (p.map (fun x => pairPaths (B x) (X x))) →
    processEntropy (p.map B) = 0 →
    ∀ K : Ω → Path (ProbabilityMeasure E),
    let P : Measure Ω := p
    RecoveryBridgeSpecs.RealizationProduct P B X K →
    ∃ k : Path E → Path (ProbabilityMeasure E),
      (K =ᵐ[P] k ∘ X) ∧ ObservedKernel (p.map X) k ∧
      kernelField P K = remotePast P X ∧
      kernelField P K = remoteFuture P X ∧
      kernelField P K = twoSidedTail P X ∧
      (∀ j : ℤ, IsConditionalLaw P (observedField P X {i | i < j})
        (fun x => X x j) (fun x => K x j)) ∧
      (∀ J : Finset ℤ, IsConditionalLaw P (observedField P X (↑J : Set ℤ)ᶜ)
        (fun x (i : J) => X x i) (finiteKernelProduct K J)) ∧
      (∀ (J : Finset ℤ) (hJ : J.Nonempty),
        IsConditionalLaw P (observedField P X {i | i < J.min' hJ})
          (fun x (i : J) => X x i) (finiteKernelProduct K J)) ∧
      processEntropy (p.map X) = ∫⁻ x, atomicEntropy (K x 0) ∂P.completion

/-- Conditional probabilities of each finite quantization converge in L² using
only the past observations of that same quantization. -/
def QuantizedPrediction : Prop :=
  ∀ {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ (b : E → B), Measurable b → ∀ (j : ℤ) (a : B),
    let P : Measure (Path (A × E)) := μ
    let Y (x : Path (A × E)) (i : ℤ) := b (x i).2
    let F (n : ℕ) := observedField P Y {i | j - (n : ℤ) ≤ i ∧ i < j}
    let V : NullMeasurableSpace (Path (A × E)) P → ℝ :=
      (Y · j) ⁻¹' {a} |>.indicator (fun _ => 1)
    let R := P.completion
    Tendsto (fun n => eLpNorm
      (R[V | F n] - fun x => ((K x j : Measure E) (b ⁻¹' {a})).toReal) 2 R) atTop (𝓝 0)

/-- Agreement on one countable generating π-system determines the whole kernel
path, with a single exceptional null set. -/
def KernelDetermination : Prop :=
  ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (C : Set (Set E)), C.Countable →
    MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace E) →
    IsPiSystem C →
    ∀ (p q : Ω → Path (ProbabilityMeasure E)),
      (∀ j : ℤ, ∀ s ∈ C,
        (fun x => (p x j : Measure E) s) =ᵐ[P] (fun x => (q x j : Measure E) s)) →
      p =ᵐ[P] q

/-- Uniqueness on the observed law holds jointly at every site. -/
def ObservedUniqueness : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (ν : ProcessLaw E) (k l : Path E → Path (ProbabilityMeasure E)),
    let Q : Measure (Path E) := ν
    (∀ j : ℤ, IsConditionalLaw Q (observedField Q id {i | i < j}) (fun x => x j) (fun x => k x j)) →
    (∀ j : ℤ, IsConditionalLaw Q (observedField Q id {i | i < j}) (fun x => x j) (fun x => l x j)) →
    k =ᵐ[Q] l

end ArithmeticShiftLaws.KernelFieldsSpecs
