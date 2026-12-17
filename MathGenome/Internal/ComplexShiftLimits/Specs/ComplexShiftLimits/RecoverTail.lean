import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RecoverPast

open MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw)
open ComplexShiftLimits.EntropySpec

namespace ComplexShiftLimits.RecoverTail.Specs

/-- Every event in the completed two-sided tail belongs to the completed kernel field. -/
def TwoSidedLE : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
      twoSidedTail (μ : Measure _) (fun x i => (x i).2) ≤ kernelField (μ : Measure _) K

/-- All three completed tail fields coincide with the completed kernel field. -/
def TailFields : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
      kernelField (μ : Measure _) K = remotePast (μ : Measure _) (fun x i => (x i).2) ∧
      kernelField (μ : Measure _) K = remoteFuture (μ : Measure _) (fun x i => (x i).2) ∧
      kernelField (μ : Measure _) K = twoSidedTail (μ : Measure _) (fun x i => (x i).2)

/-- Given all observations outside a finite block, its conditional law is the
product of its one-site kernels. This includes the empty block. -/
def BlockGivenOutside : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ J : Finset ℤ,
      IsConditionalLaw (μ : Measure _)
        (observedField (μ : Measure _) (fun x i => (x i).2) (↑J : Set ℤ)ᶜ)
        (fun x (j : J) => (x j).2) (finiteKernelProduct K J)

/-- The same conditional law holds given the observations strictly before the
minimum of a nonempty finite block. -/
def BlockGivenPast : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ (J : Finset ℤ) (hJ : J.Nonempty),
      IsConditionalLaw (μ : Measure _)
        (observedField (μ : Measure _) (fun x i => (x i).2) {i | i < J.min' hJ})
        (fun x (j : J) => (x j).2) (finiteKernelProduct K J)


end ComplexShiftLimits.RecoverTail.Specs
