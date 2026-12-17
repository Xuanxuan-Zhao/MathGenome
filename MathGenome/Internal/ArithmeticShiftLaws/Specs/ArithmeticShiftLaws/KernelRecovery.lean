import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.JoinPersistence
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrefixProduct

open MeasureTheory Set
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding)
open ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)

namespace ArithmeticShiftLaws.KernelRecoverySpecs

universe u v w z

/-- The recovered process is a zero-entropy stationary factor of the observation.
Its whole-path conditional distribution is the product of its one-site laws. -/
def RecoveredKernel {E : Type u} [MeasurableSpace E] (ν : ProcessLaw E)
    (k : Path E → Path (ProbabilityMeasure E)) : Prop :=
  let Q : Measure (Path E) := ν
  KernelFieldsSpecs.ObservedKernel ν k ∧
  Measurable k ∧
  Stationary (ν.map (fun x => pairPaths (k x) x)) ∧
  processEntropy (ν.map k) = 0 ∧
  IsConditionalLaw Q (kernelField Q k) id (pathProduct k)

/-- Recovery of the conditional laws. The version on the observed path space
works for every conditional-product witness of the same observed law. -/
def Recovery : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] (ν : ProcessLaw E),
    ConditionalLawSpec.hasConditionalProductValue.{u,v} ν →
    ∃ k : Path E → Path (ProbabilityMeasure E),
      RecoveredKernel ν k ∧
      ∀ {A : Type w} [MeasurableSpace A] [StandardBorelSpace A]
        (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
        secondProcessMarginal μ = ν →
        ConditionalLawSpec.isConditionalProductJoiningValue μ K →
        K =ᵐ[(μ : Measure (Path (A × E)))] fun x => k (fun j => (x j).2)

/-- The field and prediction identities also hold on the probability space
supporting a stationary realization, including the path product given its kernel. -/
def RealizedRecovery : Prop :=
  ∀ {Ω : Type z} {A : Type v} {E : Type u}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (p : ProbabilityMeasure Ω) (B : Ω → Path A) (X : Ω → Path E),
    Measurable B → Measurable X →
    Stationary (p.map (fun x => pairPaths (B x) (X x))) →
    processEntropy (p.map B) = 0 →
    ∀ K : Ω → Path (ProbabilityMeasure E),
    let P : Measure Ω := p
    RecoveryBridgeSpecs.RealizationProduct P B X K →
    ∃ k : Path E → Path (ProbabilityMeasure E),
      RecoveredKernel (p.map X) k ∧
      (K =ᵐ[P] k ∘ X) ∧
      kernelField P K = remotePast P X ∧
      kernelField P K = remoteFuture P X ∧
      kernelField P K = twoSidedTail P X ∧
      (∀ j : ℤ, IsConditionalLaw P (observedField P X {i | i < j})
        (fun x => X x j) (fun x => K x j)) ∧
      IsConditionalLaw P (kernelField P K) X (pathProduct K) ∧
      processEntropy (p.map X) = ∫⁻ x, atomicEntropy (K x 0) ∂P.completion

/-- In any stationary joining with a zero-entropy process, the conditional law
of the observed path given the kernel and that process is still the path product.
The joined process itself has the conditional product property. -/
def Adjoin : Prop :=
  ∀ {E : Type u} {W : Type w} [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace W] [StandardBorelSpace W] (η : ProcessLaw (E × W)),
    Stationary η →
    ConditionalLawSpec.hasConditionalProductValue.{u,v} (firstProcessMarginal η) →
    processEntropy (secondProcessMarginal η) = 0 →
    ∃ k : Path E → Path (ProbabilityMeasure E),
      RecoveredKernel (firstProcessMarginal η) k ∧
      (let P : Measure (Path (E × W)) := η
       let X (x : Path (E × W)) (i : ℤ) := (x i).1
       let Y (x : Path (E × W)) (i : ℤ) := (x i).2
       IsConditionalLaw P (JoinPersistenceSpecs.kernelAndBackground P (k ∘ X) Y)
         X (pathProduct (k ∘ X))) ∧
      ConditionalLawSpec.hasConditionalProductValue.{max u w,max v w} η

/-- Applying the same Borel map at each site preserves the property. -/
def SiteMap : Prop :=
  ∀ {E : Type u} {F : Type w} [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace F] [StandardBorelSpace F]
    (ν : ProcessLaw E) (b : E → F), Measurable b →
    ConditionalLawSpec.hasConditionalProductValue.{u,v} ν →
    ConditionalLawSpec.hasConditionalProductValue.{w,v} (ν.map (symbolCoding b))

/-- The finite-prefix witnesses may be chosen separately. -/
def CountableVector : Prop :=
  ∀ {E : ℕ → Type u} [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    (ν : ProcessLaw ((i : ℕ) → E i)), Stationary ν →
    (∀ n, ConditionalLawSpec.hasConditionalProductValue.{u,v}
      (ν.map (PrefixProductSpecs.prefixPath n))) →
    ConditionalLawSpec.hasConditionalProductValue.{u,u} ν

end ArithmeticShiftLaws.KernelRecoverySpecs
