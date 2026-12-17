import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConditionalLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionOnKernel

open Filter MeasureTheory Set
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.RecoveryBridgeSpecs

variable {Ω A E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]

/-- Conditional product identities on an arbitrary realization, over the completed
field of the whole background. Stationarity and entropy belong to the path laws. -/
def RealizationProduct (P : Measure Ω) (B : Ω → Path A) (X : Ω → Path E)
    (K : Ω → Path (ProbabilityMeasure E)) : Prop :=
  let G := observedField P B univ
  (∀ i : ℤ, @IsConditionalLaw Ω _ mΩ _ P G (fun x => X x i) (fun x => K x i)) ∧
    ∀ J : Finset ℤ, @IsConditionalLaw Ω _ mΩ _ P G (fun x (i : J) => X x i) (finiteKernelProduct K J)

def SiteVersions : Prop :=
  ∀ {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E] (P : ProbabilityMeasure Ω)
    (B : Ω → Path A) (X : Ω → Path E), Measurable B → Measurable X →
    ∃ k : Path A → Path (ProbabilityMeasure E), Measurable k ∧
      ∀ i : ℤ, IsConditionalLaw (P : Measure Ω) (observedField (P : Measure Ω) B univ)
        (fun x => X x i) (fun x => k (B x) i)

def ConditionalLawUnique : Prop :=
  ∀ {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    (P : ProbabilityMeasure Ω) (G : MeasurableSpace Ω),
    G ≤ @completedField Ω m (@ProbabilityMeasure.toMeasure Ω m P) m →
    ∀ (Y : Ω → E) (p q : Ω → ProbabilityMeasure E),
      @IsConditionalLaw Ω E m _ (@ProbabilityMeasure.toMeasure Ω m P) G Y p →
      @IsConditionalLaw Ω E m _ (@ProbabilityMeasure.toMeasure Ω m P) G Y q →
      p =ᵐ[(@ProbabilityMeasure.toMeasure Ω m P)] q

def JoiningRecovery : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    ConditionalLawSpec.isConditionalProductJoiningValue μ K ↔ RecoveryHypotheses μ K

/-- Passing to the joint path law and pulling the kernels back preserve the product
identities. The canonical version can be chosen Borel as a function of the background. -/
def RealizationRecovery : Prop :=
  ∀ {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (P : ProbabilityMeasure Ω) (B : Ω → Path A) (X : Ω → Path E),
    Measurable B → Measurable X →
    ∀ K : Ω → Path (ProbabilityMeasure E),
    let μ := P.map (fun x => pairPaths (B x) (X x))
    (Stationary μ ∧ processEntropy (P.map B) = 0 ∧ RealizationProduct (P : Measure Ω) B X K) ↔
      ∃ k : Path A → Path (ProbabilityMeasure E), Measurable k ∧
        (K =ᵐ[(P : Measure Ω)] k ∘ B) ∧
        RecoveryHypotheses μ (fun x => k (fun i => (x i).1))

def ProductsOverKernel : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ J : Finset ℤ,
      IsConditionalLaw (μ : Measure (Path (A × E))) (kernelField (μ : Measure _) K)
        (fun x (i : J) => (x i).2) (finiteKernelProduct K J)

abbrev KernelStationaryZero.{u, v} := ComplexShiftLimits.ConditionOnKernel.Specs.stationaryZero.{u, v}

end ArithmeticShiftLaws.RecoveryBridgeSpecs
