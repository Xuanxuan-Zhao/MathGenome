import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

namespace Specs.JointAnalysis.AN03.Tightness

universe u v

def UniformlyTightType :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S],
    Set (FiniteMeasure S) → Prop

def UniformlyTightValue {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (A : Set (FiniteMeasure S)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set S, IsCompact K ∧
    (⨆ μ ∈ A, (μ : Measure S) Kᶜ) < ε

def TightType :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S],
    FiniteMeasure S → Prop

def TightValue {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : FiniteMeasure S) : Prop :=
  UniformlyTightValue {μ}

def WeaklyConvergesType :=
  ∀ {ι : Type u} {S : Type v} [MetricSpace S] [MeasurableSpace S] [BorelSpace S],
    Filter ι → (ι → FiniteMeasure S) → FiniteMeasure S → Prop

def WeaklyConvergesValue {ι : Type u} {S : Type v} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (l : Filter ι) (μ : ι → FiniteMeasure S) (ν : FiniteMeasure S) : Prop :=
  ∀ f : S →ᵇ ℝ, Tendsto (fun i => ∫ x, f x ∂(μ i : Measure S)) l
    (𝓝 (∫ x, f x ∂(ν : Measure S)))

def empty_sup : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] (K : Set S),
    (⨆ μ ∈ (∅ : Set (FiniteMeasure S)), (μ : Measure S) Kᶜ) = 0

def probability_topology : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S],
    (inferInstance : TopologicalSpace (ProbabilityMeasure S)) =
      ⨅ f : S →ᵇ ℝ, TopologicalSpace.induced
        (fun μ : ProbabilityMeasure S => ∫ x, f x ∂(μ : Measure S)) inferInstance

def probability_tendsto_iff : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ℕ → ProbabilityMeasure S) (ν : ProbabilityMeasure S),
    Tendsto μ atTop (𝓝 ν) ↔
      WeaklyConvergesValue atTop (fun n => (μ n).toFiniteMeasure) ν.toFiniteMeasure

end Specs.JointAnalysis.AN03.Tightness
