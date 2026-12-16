import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace ShiftLimits.RankedFactorsSpec

open ListsSpec MarksSpec

noncomputable section

/-- The product of the one-site ranked factor and Gaussian laws. -/
def siteLaw {d : ℕ} (cov : MarkCovariance d) :
    ProbabilityMeasure (LengthSequence × MarkVector d) :=
  ⟨(poissonDirichletOne : Measure LengthSequence).prod
    (markGaussian cov : Measure (MarkVector d)), inferInstance⟩

/-- Full ranked factors with the original denominator and arbitrary endpoint values. -/
def observedLaw {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d)
    (outside : ProcessSpec.Path (LengthSequence × MarkVector d)) :
    ProcessSpec.ProcessLaw (LengthSequence × MarkVector d) :=
  ProcessSpec.empiricalLaw
    (extendObservation N (fun m => (primeFactorLengths m, centeredMarkSum N b m)) outside) N

/-- Corollary 8.2 on every finite set of distinct signed shifts. -/
def finiteConvergenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d)
    (outside : ℕ → ProcessSpec.Path (LengthSequence × MarkVector d)) (H : Finset ℤ),
    ∀ f : (H → LengthSequence × MarkVector d) →ᵇ ℝ,
      Tendsto (fun j => ∫ x, f x ∂(ProcessSpec.finiteMarginal H
        (observedLaw (N j) (M.marks j) (outside j)) : Measure _)) atTop
        (𝓝 (∫ x, f x ∂(ProcessSpec.finiteMarginal H
          (ProcessSpec.iid (siteLaw M.covariance)) : Measure _)))

/-- Simultaneous weak convergence of the two-sided observation law. -/
def processConvergenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d)
    (outside : ℕ → ProcessSpec.Path (LengthSequence × MarkVector d)),
    ∀ f : (ProcessSpec.Path (LengthSequence × MarkVector d)) →ᵇ ℝ,
      Tendsto (fun j => ∫ x, f x ∂(observedLaw (N j) (M.marks j) (outside j) : Measure _))
        atTop (𝓝 (∫ x, f x ∂(ProcessSpec.iid (siteLaw M.covariance) : Measure _)))

end

end ShiftLimits.RankedFactorsSpec
