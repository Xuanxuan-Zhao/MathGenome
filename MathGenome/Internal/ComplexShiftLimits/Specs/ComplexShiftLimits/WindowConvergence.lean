import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.Topology.MetricSpace.Polish

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.WindowConvergenceSpec

/-- Weak convergence on a countable product is tested on all fixed finite
coordinate projections to the corresponding projection of the proposed limit. -/
def productStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (laws : ℕ → ProbabilityMeasure (∀ i, E i)) (limit : ProbabilityMeasure (∀ i, E i)),
    Tendsto laws atTop (𝓝 limit) ↔ ∀ H : Finset ι,
      Tendsto (fun n => (laws n).map H.restrict) atTop (𝓝 (limit.map H.restrict))

/-- The window can contain any fixed finite set of signed sites. The alphabet
can itself be a finite product, so the window retains the joint observation. -/
def pathStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (laws : ℕ → ShiftSpec.ProcessLaw E) (limit : ShiftSpec.ProcessLaw E),
    Tendsto laws atTop (𝓝 limit) ↔ ∀ H : Finset ℤ,
      Tendsto (fun n => ShiftLimits.ProcessSpec.finiteMarginal H (laws n))
        atTop (𝓝 (ShiftLimits.ProcessSpec.finiteMarginal H limit))

/-- A jointly observed mark is kept whole in every finite window. This includes
compact Polish marks and also allows the mark space to be noncompact Polish. -/
def markedStatement : Prop :=
  ∀ {M E : Type*} [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (laws : ℕ → ProbabilityMeasure (M × ShiftSpec.Path E))
    (limit : ProbabilityMeasure (M × ShiftSpec.Path E)),
    Tendsto laws atTop (𝓝 limit) ↔ ∀ H : Finset ℤ,
      Tendsto (fun n => (laws n).map
        (fun x => (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2))) atTop
        (𝓝 (limit.map (fun x => (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2))))

end ComplexShiftLimits.WindowConvergenceSpec
