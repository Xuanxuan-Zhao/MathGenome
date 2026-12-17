import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy

open MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw secondProcessMarginal)
open ComplexShiftLimits.EntropySpec

namespace ComplexShiftLimits.RecoverySpec

/-- Recovery of the completed kernel field, the finite-block conditional laws,
and the entropy rate in bits (including infinite entropy). -/
def Recovery : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K →
    let P : Measure (Path (A × E)) := μ
    let X : Path (A × E) → Path E := fun x i => (x i).2
    kernelField P K = remotePast P X ∧
      kernelField P K = remoteFuture P X ∧
      kernelField P K = twoSidedTail P X ∧
      IsPinskerField μ (MeasurableSpace.comap X inferInstance) (kernelField P K) ∧
      (∀ J : Finset ℤ,
        IsConditionalLaw P (observedField P X (↑J : Set ℤ)ᶜ)
          (fun x (j : J) => X x j) (finiteKernelProduct K J)) ∧
      (∀ (J : Finset ℤ) (hJ : J.Nonempty),
        IsConditionalLaw P (observedField P X {i | i < J.min' hJ})
          (fun x (j : J) => X x j) (finiteKernelProduct K J)) ∧
      processEntropy (secondProcessMarginal μ) =
        ∫⁻ x, atomicEntropy (K x 0) ∂P.completion

end ComplexShiftLimits.RecoverySpec
