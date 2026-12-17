import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy
import Mathlib.Probability.ProductMeasure

open MeasureTheory Set

namespace ComplexShiftLimits.ConditionOnKernel.Specs

open ShiftSpec (Path ProcessLaw)
open EntropySpec

variable {E : Type*} [MeasurableSpace E]

/-- The probability product of the one-site laws over an arbitrary subfamily. -/
noncomputable def subfamilyProduct {Ω : Type*} (K : Ω → Path (ProbabilityMeasure E))
    (I : Set ℤ) (x : Ω) : ProbabilityMeasure (I → E) :=
  ⟨Measure.infinitePi (fun i : I => (K x i : Measure E)), inferInstance⟩

/-- The probability product over the entire path. -/
noncomputable def pathProduct {Ω : Type*} (K : Ω → Path (ProbabilityMeasure E))
    (x : Ω) : ProbabilityMeasure (Path E) :=
  ⟨Measure.infinitePi (fun i => (K x i : Measure E)), inferInstance⟩

/-- The distribution of the kernel path uses the completed joint law because
the background measurability in the recovery hypotheses is modulo null sets. -/
def stationaryZero : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E] (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
    let ν := (completedLaw μ).map K
    ShiftLimits.ProcessSpec.Stationary ν ∧ processEntropy ν = 0

/-- The entire observed path, conditioned on the kernel path, has product law. -/
def conditionalPath : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E] (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
    IsConditionalLaw (μ : Measure _) (kernelField (μ : Measure _) K)
      (fun x i => (x i).2) (pathProduct K)

/-- Given the kernel path, the joint conditional law of disjoint subfamilies
is the product of their respective conditional laws. -/
def conditionalDisjoint : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E] (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ (I J : Set ℤ), Disjoint I J →
    IsConditionalLaw (μ : Measure _) (kernelField (μ : Measure _) K)
      (fun x => ((fun i : I => (x i).2), (fun j : J => (x j).2)))
      (fun x => ⟨(subfamilyProduct K I x : Measure _).prod (subfamilyProduct K J x), inferInstance⟩)

/-- The finite product stays the conditional law when any outside subfamily
is adjoined to the completed field of the kernel path. -/
def conditionalBlockOutside : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E] (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ (J : Finset ℤ) (I : Set ℤ), Disjoint (↑J : Set ℤ) I →
    IsConditionalLaw (μ : Measure _)
      (kernelField (μ : Measure _) K ⊔ observedField (μ : Measure _) (fun x i => (x i).2) I)
      (fun x (j : J) => (x j).2) (finiteKernelProduct K J)

end ComplexShiftLimits.ConditionOnKernel.Specs
