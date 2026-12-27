import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Tightness
import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch06.Portmanteau
import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch06.SeparableWeakMetrization

open MeasureTheory Filter Topology Set BoundedContinuousFunction

namespace JointAnalysis.AN03.D03_02

universe u

variable {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

theorem weak_iff_closed
    (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) :
    Tightness.WeaklyConverges atTop (fun n => (μs n).toFiniteMeasure) μ.toFiniteMeasure ↔
      ∀ F : Set S, IsClosed F → limsup (fun n => (μs n : Measure S) F) atTop ≤ (μ : Measure S) F :=
  (Tightness.probability_tendsto_iff μs μ).symm.trans
    (ProbabilityFoundations.Ch06.weaklyConverges_iff_closed μs μ)

theorem weak_iff_open
    (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) :
    Tightness.WeaklyConverges atTop (fun n => (μs n).toFiniteMeasure) μ.toFiniteMeasure ↔
      ∀ U : Set S, IsOpen U → (μ : Measure S) U ≤ liminf (fun n => (μs n : Measure S) U) atTop :=
  (Tightness.probability_tendsto_iff μs μ).symm.trans
    (ProbabilityFoundations.Ch06.weaklyConverges_iff_open μs μ)

theorem weak_iff_continuitySets
    (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) :
    Tightness.WeaklyConverges atTop (fun n => (μs n).toFiniteMeasure) μ.toFiniteMeasure ↔
      ∀ A : Set S, MeasurableSet A ∧ (μ : Measure S) (frontier A) = 0 →
        Tendsto (fun n => (μs n : Measure S) A) atTop (𝓝 ((μ : Measure S) A)) :=
  (Tightness.probability_tendsto_iff μs μ).symm.trans
    (ProbabilityFoundations.Ch06.weaklyConverges_iff_continuitySets μs μ)

theorem prokhorov_metrizes_weak [TopologicalSpace.SeparableSpace S] :
    ∃ m : MetricSpace (ProbabilityMeasure S),
      (∀ μ ν, @dist _ m.toDist μ ν = ProbabilityFoundations.Ch06.prokhorovDist μ ν) ∧
      m.toUniformSpace.toTopologicalSpace = ProbabilityFoundations.Ch06.weakTopology (S := S) :=
  ProbabilityFoundations.Ch06.prokhorov_metrizes_weak

theorem boundedLipschitz_metrizes_weak [TopologicalSpace.SeparableSpace S] :
    ∃ m : MetricSpace (ProbabilityMeasure S),
      (∀ μ ν, @dist _ m.toDist μ ν = ProbabilityFoundations.Ch06.boundedLipschitzDist μ ν) ∧
      m.toUniformSpace.toTopologicalSpace = ProbabilityFoundations.Ch06.weakTopology (S := S) :=
  ProbabilityFoundations.Ch06.boundedLipschitz_metrizes_weak

end JointAnalysis.AN03.D03_02
