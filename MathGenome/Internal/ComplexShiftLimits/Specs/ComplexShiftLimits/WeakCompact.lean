import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Weak subsequential compactness of laws on compact metrizable spaces. -/

namespace ComplexShiftLimits.Specs

open Filter MeasureTheory TopologicalSpace
open scoped NNReal Topology

universe u

/-- Every sequence of Borel probability laws on a compact metric space has a
subsequence converging in the weak topology. -/
def probabilityMeasureSubsequence : Prop :=
  ∀ {E : Type u} [TopologicalSpace E] [MetrizableSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : ℕ → ProbabilityMeasure E),
    ∃ (ν : ProbabilityMeasure E) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν)

/-- Uniformly mass-bounded finite nonnegative Borel measures on a compact metric
space have a weakly convergent subsequence whose limit satisfies the same bound.
The bound and the limiting mass may be zero. -/
def finiteMeasureSubsequence : Prop :=
  ∀ {E : Type u} [TopologicalSpace E] [MetrizableSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E] (C : ℝ≥0) (μ : ℕ → FiniteMeasure E),
    (∀ n, (μ n).mass ≤ C) →
    ∃ (ν : FiniteMeasure E) (φ : ℕ → ℕ),
      ν.mass ≤ C ∧ StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν)

end ComplexShiftLimits.Specs
