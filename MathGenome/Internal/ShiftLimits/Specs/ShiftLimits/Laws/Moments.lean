import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ShiftLimits.MomentsSpec

noncomputable section

/-- The complex character indexed by the exponents on the finite set of sites `H`.
Exponents outside `H` are immaterial. -/
def circleMonomial {ι : Type*} (H : Finset ι) (a : ι → ℤ) (x : ι → Circle) : ℂ :=
  ∏ i ∈ H, (x i : ℂ) ^ a i

/-- The one-site Fourier coefficient with exponent `a`. -/
def fourierMoment (ν : ProbabilityMeasure Circle) (a : ℤ) : ℂ :=
  ∫ z : Circle, (z : ℂ) ^ a ∂(ν : Measure Circle)

/-- The expectation of the monomial in the indicated coordinates of a circle process. -/
def processMoment (μ : ProcessSpec.ProcessLaw Circle) (H : Finset ℤ) (a : ℤ → ℤ) : ℂ :=
  ∫ x : ProcessSpec.Path Circle, circleMonomial H a x ∂(μ : Measure (ProcessSpec.Path Circle))

abbrev circleMonomialType := type_of% @circleMonomial
abbrev fourierMomentType := type_of% @fourierMoment
abbrev processMomentType := type_of% @processMoment

def fourierMomentNegStatement : Prop :=
  ∀ (ν : ProbabilityMeasure Circle) (a : ℤ),
    fourierMoment ν (-a) = conj (fourierMoment ν a)

def fourierMomentZeroStatement : Prop :=
  ∀ ν : ProbabilityMeasure Circle, fourierMoment ν 0 = 1

def processMomentEmptyStatement : Prop :=
  ∀ (μ : ProcessSpec.ProcessLaw Circle) (a : ℤ → ℤ), processMoment μ ∅ a = 1

end

end ShiftLimits.MomentsSpec
