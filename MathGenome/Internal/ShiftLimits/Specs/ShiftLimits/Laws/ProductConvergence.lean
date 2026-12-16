import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.MetricSpace.Polish

open Filter MeasureTheory Set
open scoped Topology

namespace ShiftLimits.ProductConvergenceSpec

/-- Finite coordinate marginals determine a law on the product sigma field. -/
def extStatement : Prop :=
  ∀ {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ ν : ProbabilityMeasure (∀ i, E i)),
    (∀ H : Finset ι, μ.map H.restrict = ν.map H.restrict) → μ = ν

/-- Uniform tightness of the coordinate laws gives uniform tightness on the product. -/
def tightStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, OpensMeasurableSpace (E i)] [∀ i, T2Space (E i)]
    (S : Set (ProbabilityMeasure (∀ i, E i))),
    (∀ i, IsTightMeasureSet
      {((μ.map (fun x => x i) : ProbabilityMeasure (E i)) : Measure (E i)) | μ ∈ S}) →
    IsTightMeasureSet {((μ : ProbabilityMeasure (∀ i, E i)) : Measure (∀ i, E i)) | μ ∈ S}

/-- Weak convergence on a countable product of Polish spaces is equivalent to weak
convergence of each finite coordinate projection to that of the given law. -/
def tendstoStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (μs : ℕ → ProbabilityMeasure (∀ i, E i)) (μ : ProbabilityMeasure (∀ i, E i)),
    ProcessSpec.WeakConverges atTop μs μ ↔ ∀ H : Finset ι,
      ProcessSpec.WeakConverges atTop (fun n => (μs n).map H.restrict) (μ.map H.restrict)

/-- The product convergence criterion in the two-sided process interface. -/
def processTendstoStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (μs : ℕ → ProcessSpec.ProcessLaw E) (μ : ProcessSpec.ProcessLaw E),
    ProcessSpec.WeakConverges atTop μs μ ↔ ∀ H : Finset ℤ,
      ProcessSpec.WeakConverges atTop (fun n => ProcessSpec.finiteMarginal H (μs n))
        (ProcessSpec.finiteMarginal H μ)

/-- The iid law is characterized by its finite product laws. -/
def iidStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (μ : ProcessSpec.ProcessLaw E) (ν : ProbabilityMeasure E),
    μ = ProcessSpec.iid ν ↔
      ∀ H : Finset ℤ, (ProcessSpec.finiteMarginal H μ : Measure (H → E)) =
        Measure.pi (fun _ : H => (ν : Measure E))

end ShiftLimits.ProductConvergenceSpec
