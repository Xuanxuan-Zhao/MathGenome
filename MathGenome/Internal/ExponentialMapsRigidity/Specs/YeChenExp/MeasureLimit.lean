import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.Basic

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.MeasureLimit

universe u v

/-- Limits in the weak topology on probability measures. -/
def weak_ultralimit_existsUnique_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {ι : Type v}
    [CompactSpace X] (U : Ultrafilter ι) (μs : ι → ProbabilityMeasure X),
    ∃! μ, Tendsto μs U.toFilter (𝓝 μ)

def weak_subsequence_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μs : ℕ → ProbabilityMeasure X), ∃ (μ : ProbabilityMeasure X) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (μs ∘ k) atTop (𝓝 μ)

def probability_support_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : ProbabilityMeasure X),
    let S := (μ : Measure X).support
    IsClosed S ∧ IsCompact S ∧ S.Nonempty ∧ (μ : Measure X) S = 1

def probability_lift_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y), Continuous f → Function.Surjective f →
    ∀ ν : ProbabilityMeasure Y, ∃ μ : ProbabilityMeasure X, μ.map f = ν

def mem_probability_support_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] (μ : ProbabilityMeasure X) (x : X),
    x ∈ (μ : Measure X).support ↔ ∀ V ∈ 𝓝 x, 0 < (μ : Measure X) V

def weak_limit_open_le_liminf_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type v} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X},
    Tendsto μs l (𝓝 μ) → ∀ G : Set X, IsOpen G →
      (μ : Measure X) G ≤ l.liminf (fun i => (μs i : Measure X) G)

def weak_limit_closed_limsup_le_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type v} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X},
    Tendsto μs l (𝓝 μ) → ∀ F : Set X, IsClosed F →
      l.limsup (fun i => (μs i : Measure X) F) ≤ (μ : Measure X) F

def weak_limit_continuity_set_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type v} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X},
    Tendsto μs l (𝓝 μ) → ∀ A : Set X, (μ : Measure X) (frontier A) = 0 →
      Tendsto (fun i => (μs i : Measure X) A) l (𝓝 ((μ : Measure X) A))

/-- Every open neighborhood of the support receives mass tending to one. -/
def weak_limit_support_concentration_type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type v} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    [CompactSpace X],
    Tendsto μs l (𝓝 μ) → ∀ G : Set X, IsOpen G → (μ : Measure X).support ⊆ G →
      Tendsto (fun i => (μs i : Measure X) G) l (𝓝 1)

end Specs.YeChenExp.MeasureLimit
