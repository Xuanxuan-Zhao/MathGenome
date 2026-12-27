import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch06.WeakFramework

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

namespace JointAnalysis.AN03.Tightness

universe u v

def UniformlyTight {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (A : Set (FiniteMeasure S)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set S, IsCompact K ∧
    (⨆ μ ∈ A, (μ : Measure S) Kᶜ) < ε

def Tight {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : FiniteMeasure S) : Prop :=
  UniformlyTight {μ}

def WeaklyConverges {ι : Type u} {S : Type v} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (l : Filter ι) (μ : ι → FiniteMeasure S) (ν : FiniteMeasure S) : Prop :=
  ∀ f : S →ᵇ ℝ, Tendsto (fun i => ∫ x, f x ∂(μ i : Measure S)) l
    (𝓝 (∫ x, f x ∂(ν : Measure S)))

theorem empty_sup {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] (K : Set S) :
    (⨆ μ ∈ (∅ : Set (FiniteMeasure S)), (μ : Measure S) Kᶜ) = 0 := by
  simp

theorem probability_topology {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] :
    (inferInstance : TopologicalSpace (ProbabilityMeasure S)) =
      ⨅ f : S →ᵇ ℝ, TopologicalSpace.induced
        (fun μ : ProbabilityMeasure S => ∫ x, f x ∂(μ : Measure S)) inferInstance := by
  exact ProbabilityFoundations.Ch06.weakTopology_eq.symm

theorem probability_tendsto_iff {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ℕ → ProbabilityMeasure S) (ν : ProbabilityMeasure S) :
    Tendsto μ atTop (𝓝 ν) ↔
      WeaklyConverges atTop (fun n => (μ n).toFiniteMeasure) ν.toFiniteMeasure := by
  exact ProbabilityFoundations.Ch06.weaklyConverges_iff_integrals atTop μ ν

end JointAnalysis.AN03.Tightness
