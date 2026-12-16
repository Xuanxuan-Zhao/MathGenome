import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.TorusTestsSpec

noncomputable section

/-- The expected signed monomial on the finite set of coordinates `H`. -/
def moment {ι : Type*} (μ : ProbabilityMeasure (ι → Circle)) (H : Finset ι)
    (a : ι → ℤ) : ℂ :=
  ∫ x, MomentsSpec.circleMonomial H a x ∂(μ : Measure (ι → Circle))

abbrev momentType := type_of% @moment

/-- All finite signed moments determine the entire joint law. -/
def uniquenessStatement : Prop :=
  ∀ {ι : Type*} (μ ν : ProbabilityMeasure (ι → Circle)),
    μ = ν ↔ ∀ (H : Finset ι) (a : ι → ℤ), moment μ H a = moment ν H a

/-- Convergence of all signed moments to those of the specified law is equivalent
to weak convergence on the countable product. -/
def convergenceStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] (μs : ℕ → ProbabilityMeasure (ι → Circle))
      (μ : ProbabilityMeasure (ι → Circle)),
    ProcessSpec.WeakConverges atTop μs μ ↔
      ∀ (H : Finset ι) (a : ι → ℤ),
        Tendsto (fun n => moment (μs n) H a) atTop (𝓝 (moment μ H a))

/-- Factorization into the coefficients of specified one-site laws characterizes their
product measure. The site laws may differ. -/
def productStatement : Prop :=
  ∀ {ι : Type*} (μ : ProbabilityMeasure (ι → Circle)) (ν : ι → ProbabilityMeasure Circle),
    (μ : Measure (ι → Circle)) = Measure.infinitePi (fun i => (ν i : Measure Circle)) ↔
      ∀ (H : Finset ι) (a : ι → ℤ),
        moment μ H a = ∏ i ∈ H, MomentsSpec.fourierMoment (ν i) (a i)

def processUniquenessStatement : Prop :=
  ∀ (μ ν : ProcessSpec.ProcessLaw Circle),
    μ = ν ↔ ∀ (H : Finset ℤ) (a : ℤ → ℤ),
      MomentsSpec.processMoment μ H a = MomentsSpec.processMoment ν H a

def processConvergenceStatement : Prop :=
  ∀ (μs : ℕ → ProcessSpec.ProcessLaw Circle) (μ : ProcessSpec.ProcessLaw Circle),
    ProcessSpec.WeakConverges atTop μs μ ↔
      ∀ (H : Finset ℤ) (a : ℤ → ℤ),
        Tendsto (fun n => MomentsSpec.processMoment (μs n) H a) atTop
          (𝓝 (MomentsSpec.processMoment μ H a))

def processIIDStatement : Prop :=
  ∀ (μ : ProcessSpec.ProcessLaw Circle) (ν : ProbabilityMeasure Circle),
    μ = ProcessSpec.iid ν ↔ ∀ (H : Finset ℤ) (a : ℤ → ℤ),
      MomentsSpec.processMoment μ H a = ∏ i ∈ H, MomentsSpec.fourierMoment ν (a i)

end

end ShiftLimits.TorusTestsSpec
