import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Tightness

open MeasureTheory Filter Topology TopologicalSpace

namespace Specs.JointAnalysis.AN03.D03_03

universe u

def forward : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (A : Set (ProbabilityMeasure S)),
    Tightness.UniformlyTightValue (ProbabilityMeasure.toFiniteMeasure '' A) →
    IsCompact (closure A) ∧
      ∀ μ : ℕ → ProbabilityMeasure S, (∀ n, μ n ∈ A) →
        ∃ (ν : ProbabilityMeasure S) (φ : ℕ → ℕ), StrictMono φ ∧
          ν ∈ closure A ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν)

def reverse : Prop :=
  ∀ {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [CompleteSpace S] [SeparableSpace S] (A : Set (ProbabilityMeasure S)),
    (IsCompact (closure A) ∨
      ∀ μ : ℕ → ProbabilityMeasure S, (∀ n, μ n ∈ A) →
        ∃ (ν : ProbabilityMeasure S) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (μ ∘ φ) atTop (𝓝 ν)) →
    Tightness.UniformlyTightValue (ProbabilityMeasure.toFiniteMeasure '' A)

end Specs.JointAnalysis.AN03.D03_03
