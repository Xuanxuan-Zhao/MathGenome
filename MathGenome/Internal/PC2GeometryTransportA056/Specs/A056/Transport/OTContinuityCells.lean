import Mathlib.MeasureTheory.Measure.Portmanteau

open Function MeasureTheory Set Filter Topology

namespace Specs.A056.Transport

/-- The pairwise distance bound includes empty cells and implies boundedness. -/
def continuityCells : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {K : Set X}, IsCompact K →
    ∀ {δ : ℝ}, 0 < δ →
    ∃ (n : ℕ) (A : Fin n → Set X),
      K ⊆ ⋃ i, A i ∧ Pairwise (Disjoint on A) ∧
      ∀ i, MeasurableSet (A i) ∧
        (∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ δ) ∧
        (μ : Measure X) (frontier (A i)) = 0 ∧
        ∀ (ν : ℕ → ProbabilityMeasure X), Tendsto ν atTop (𝓝 μ) →
          Tendsto (fun j => ν j (A i)) atTop (𝓝 (μ (A i)))

end Specs.A056.Transport
