import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Disjoint

open MeasureTheory Set
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)

namespace ArithmeticShiftLaws.JoinPersistenceSpecs

/-- Completed information in the recovered kernel and the adjoined path. -/
abbrev kernelAndBackground {Ω E W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace W] (P : Measure Ω)
    (K : Ω → Path (ProbabilityMeasure E)) (Y : Ω → Path W) : MeasurableSpace Ω :=
  observedField P (fun x => pairPaths (K x) (Y x)) univ

/-- The path product remains the conditional law given the kernel and the
new path, which expresses conditional independence over the kernel. It is
also unchanged if the original background is retained with the new path. -/
def Persistence : Prop :=
  ∀ {Ω A E W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace W]
    [StandardBorelSpace A] [StandardBorelSpace E] [StandardBorelSpace W]
    (p : ProbabilityMeasure Ω) (B : Ω → Path A) (X : Ω → Path E) (Y : Ω → Path W),
    Measurable B → Measurable X → Measurable Y →
    let D := fun x => pairPaths (B x) (Y x)
    Stationary (p.map (fun x => pairPaths (D x) (X x))) →
    processEntropy (p.map B) = 0 → processEntropy (p.map Y) = 0 →
    ∀ K : Ω → Path (ProbabilityMeasure E),
    let P : Measure Ω := p
    RecoveryBridgeSpecs.RealizationProduct P B X K →
    (∃ k : Path E → Path (ProbabilityMeasure E), Measurable k ∧ K =ᵐ[P] k ∘ X) ∧
    IsConditionalLaw P (kernelField P K) X (pathProduct K) ∧
    IsConditionalLaw P (kernelAndBackground P K Y) X (pathProduct K) ∧
    IsConditionalLaw P (observedField P D univ) X (pathProduct K) ∧
    ∀ J : Finset ℤ, IsConditionalLaw P (kernelAndBackground P K Y)
      (fun x (j : J) => X x j) (finiteKernelProduct K J)

/-- The same recovered kernel works in every stationary joining of the
observed marginal with a zero-entropy path, even when the original background
is only given on a separate probability space. -/
def StationaryJoiningPersistence : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
    ∃ k : Path E → Path (ProbabilityMeasure E), Measurable k ∧
      (K =ᵐ[(μ : Measure (Path (A × E)))] fun x => k (fun i => (x i).2)) ∧
      ∀ {W : Type*} [MeasurableSpace W] [StandardBorelSpace W]
        (ν : ProcessLaw (E × W)), Stationary ν →
        firstProcessMarginal ν = secondProcessMarginal μ →
        processEntropy (secondProcessMarginal ν) = 0 →
        let P : Measure (Path (E × W)) := ν
        let X (x : Path (E × W)) (i : ℤ) := (x i).1
        let Y (x : Path (E × W)) (i : ℤ) := (x i).2
        let L := k ∘ X
        IsConditionalLaw P (kernelAndBackground P L Y) X (pathProduct L) ∧
        (∀ J : Finset ℤ, IsConditionalLaw P (kernelAndBackground P L Y)
          (fun x (j : J) => X x j) (finiteKernelProduct L J)) ∧
        ∀ {F : Type*} [MeasurableSpace F] [StandardBorelSpace F]
          (b : E × W → F), Measurable b →
          ∃ (ρ : ProcessLaw ((A × W) × F))
            (M : Path ((A × W) × F) → Path (ProbabilityMeasure F)),
            secondProcessMarginal ρ = ν.map (fun x i => b (x i)) ∧
            ConditionalLawSpec.isConditionalProductJoiningValue ρ M

/-- A zero-entropy path factor of the observation is measurable in the
completed recovered kernel field. -/
def PathFactor : Prop :=
  ∀ {Ω A E W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace W]
    [StandardBorelSpace A] [StandardBorelSpace E] [StandardBorelSpace W]
    (p : ProbabilityMeasure Ω) (B : Ω → Path A) (X : Ω → Path E) (Y : Ω → Path W),
    Measurable B → Measurable X → Measurable Y →
    let D := fun x => pairPaths (B x) (Y x)
    Stationary (p.map (fun x => pairPaths (D x) (X x))) →
    processEntropy (p.map B) = 0 → processEntropy (p.map Y) = 0 →
    ∀ K : Ω → Path (ProbabilityMeasure E),
    let P : Measure Ω := p
    RecoveryBridgeSpecs.RealizationProduct P B X K →
    Measurable[observedField P X univ] Y → Measurable[kernelField P K] Y

/-- Adjoining the new path and applying any Borel site map preserves the
conditional product property, witnessed by the zero-entropy joint background.
The identity site map gives the observed pair itself. -/
def AdjoinAndCode : Prop :=
  ∀ {Ω A E W F : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace E] [MeasurableSpace W] [MeasurableSpace F]
    [StandardBorelSpace A] [StandardBorelSpace E] [StandardBorelSpace W]
    [StandardBorelSpace F]
    (p : ProbabilityMeasure Ω) (B : Ω → Path A) (X : Ω → Path E) (Y : Ω → Path W),
    Measurable B → Measurable X → Measurable Y →
    let D := fun x => pairPaths (B x) (Y x)
    Stationary (p.map (fun x => pairPaths (D x) (X x))) →
    processEntropy (p.map B) = 0 → processEntropy (p.map Y) = 0 →
    ∀ K : Ω → Path (ProbabilityMeasure E),
    let P : Measure Ω := p
    RecoveryBridgeSpecs.RealizationProduct P B X K →
    ∀ (b : E × W → F), Measurable b →
    let Z (x : Ω) (i : ℤ) := b (X x i, Y x i)
    processEntropy (p.map D) = 0 ∧
    Stationary (p.map (fun x => pairPaths (D x) (Z x))) ∧
    RecoveryBridgeSpecs.RealizationProduct P D Z
      (fun x i => (K x i).map (fun e => b (e, Y x i)))

abbrev IidJoiningIndependent.{u, v} := ComplexShiftLimits.DisjointSpec.iidZeroEntropyJoiningStatement.{u, v}

end ArithmeticShiftLaws.JoinPersistenceSpecs
