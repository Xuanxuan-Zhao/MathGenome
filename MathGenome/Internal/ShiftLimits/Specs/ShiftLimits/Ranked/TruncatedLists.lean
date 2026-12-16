import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.FiniteCounts

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace ShiftLimits.TruncatedListsSpec

open ListsSpec MarksSpec

noncomputable section

/-- The finite joint observation with the common denominator `log N`,
retaining strictly larger pieces with multiplicity. -/
def finiteLaw {d : ℕ} (δ : ℝ) (N : ℕ+) (b : ℕ → MarkVector d)
    (outside : ℤ → LengthSequence × MarkVector d) (H : Finset ℤ) :
    ProbabilityMeasure (H → LengthSequence × MarkVector d) :=
  (ProcessSpec.uniformPrefix N).map fun n =>
    ProcessSpec.finiteProjection H
      (ProcessSpec.shiftedRow
        (extendObservation N (fun m =>
          (truncateLengths δ (primeFactorLengthsAt N m), centeredMarkSum N b m)) outside) n)

/-- Independent copies of the truncated Poisson–Dirichlet law paired with
an independent Gaussian mark. -/
def limitLaw {d : ℕ} (δ : ℝ) (H : Finset ℤ) (cov : MarkCovariance d) :
    ProbabilityMeasure (H → LengthSequence × MarkVector d) :=
  ⟨Measure.pi fun _ : H =>
    ((poissonDirichletOne.map (truncateLengths δ) : ProbabilityMeasure LengthSequence) :
      Measure LengthSequence).prod (markGaussian cov : Measure (MarkVector d)), inferInstance⟩

abbrev finiteLawType := type_of% @finiteLaw
abbrev limitLawType := type_of% @limitLaw

def convergenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d) (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (H : Finset ℤ) (outside : ℕ → ℤ → LengthSequence × MarkVector d),
      ∀ f : (H → LengthSequence × MarkVector d) →ᵇ ℝ,
        Tendsto (fun j => ∫ x, f x ∂(finiteLaw δ (N j) (M.marks j) (outside j) H :
          Measure (H → LengthSequence × MarkVector d))) atTop
          (𝓝 (∫ x, f x ∂(limitLaw δ H M.covariance :
            Measure (H → LengthSequence × MarkVector d))))

end

end ShiftLimits.TruncatedListsSpec
