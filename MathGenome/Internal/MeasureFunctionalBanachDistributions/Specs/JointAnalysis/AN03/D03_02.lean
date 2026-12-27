import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Tightness

open MeasureTheory Filter Topology Set BoundedContinuousFunction

namespace Specs.JointAnalysis.AN03.D03_02

universe u

def weak_iff_closed : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S),
    Tightness.WeaklyConvergesValue atTop (fun n => (μs n).toFiniteMeasure) μ.toFiniteMeasure ↔
      ∀ F : Set S, IsClosed F → limsup (fun n => (μs n : Measure S) F) atTop ≤ (μ : Measure S) F

def weak_iff_open : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S),
    Tightness.WeaklyConvergesValue atTop (fun n => (μs n).toFiniteMeasure) μ.toFiniteMeasure ↔
      ∀ U : Set S, IsOpen U → (μ : Measure S) U ≤ liminf (fun n => (μs n : Measure S) U) atTop

def weak_iff_continuitySets : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S),
    Tightness.WeaklyConvergesValue atTop (fun n => (μs n).toFiniteMeasure) μ.toFiniteMeasure ↔
      ∀ A : Set S, MeasurableSet A ∧ (μ : Measure S) (frontier A) = 0 →
        Tendsto (fun n => (μs n : Measure S) A) atTop (𝓝 ((μ : Measure S) A))

def prokhorov_metrizes_weak : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [TopologicalSpace.SeparableSpace S],
    ∃ m : MetricSpace (ProbabilityMeasure S),
      (∀ μ ν, @dist _ m.toDist μ ν = sInf {η : ℝ | 0 < η ∧
        ∀ A : Set S, MeasurableSet A →
          (μ : Measure S).real A ≤ (ν : Measure S).real {x | ∃ y ∈ A, dist x y < η} + η ∧
          (ν : Measure S).real A ≤ (μ : Measure S).real {x | ∃ y ∈ A, dist x y < η} + η}) ∧
      m.toUniformSpace.toTopologicalSpace =
        ⨅ f : S →ᵇ ℝ, TopologicalSpace.induced
          (fun μ : ProbabilityMeasure S => ∫ x, f x ∂(μ : Measure S)) inferInstance

def boundedLipschitz_metrizes_weak : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [TopologicalSpace.SeparableSpace S],
    ∃ m : MetricSpace (ProbabilityMeasure S),
      (∀ μ ν, @dist _ m.toDist μ ν = sSup {r : ℝ | ∃ f : S → ℝ,
        ((∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f) ∧
        r = |(∫ x, f x ∂(μ : Measure S)) - ∫ x, f x ∂(ν : Measure S)|}) ∧
      m.toUniformSpace.toTopologicalSpace =
        ⨅ f : S →ᵇ ℝ, TopologicalSpace.induced
          (fun μ : ProbabilityMeasure S => ∫ x, f x ∂(μ : Measure S)) inferInstance

end Specs.JointAnalysis.AN03.D03_02
