import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

open Metric

namespace A056

def fiveBallsSpec : Prop :=
  ∀ {d : ℕ} {ι : Type*} (t : Set ι) (x : ι → E d) (r : ι → ℝ) (R : ℝ),
    (∀ i ∈ t, 0 < r i) → (∀ i ∈ t, r i ≤ R) →
    ∃ u ⊆ t, u.Countable ∧ (u.PairwiseDisjoint fun i => ball (x i) (r i)) ∧
      (⋃ i ∈ t, ball (x i) (r i)) ⊆ ⋃ i ∈ u, ball (x i) (5 * r i)

end A056
