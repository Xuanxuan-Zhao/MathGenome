import Mathlib.Analysis.InnerProductSpace.Laplacian

open Set Filter
open scoped Topology InnerProductSpace
open Laplacian

namespace Specs.YeChenExp.PositiveComparison

/-- The positive maximum principle with finitely many interior punctures.
The boundary hypothesis expresses a nonpositive upper limit from the punctured set. -/
def positiveComparison_type : Prop :=
  ∀ (U P : Set ℂ) (u : ℂ → ℝ),
    IsOpen U → Bornology.IsBounded U → P.Finite → P ⊆ U →
    ContinuousOn u (U \ P) →
    (∀ z ∈ U \ P, 0 < u z → ContDiffAt ℝ 2 u z ∧ 0 < (Δ u) z) →
    (∀ z ∈ frontier U, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ w in 𝓝[U \ P] z, u w < ε) →
    (∀ z ∈ P, ∃ M : ℝ, ∀ᶠ w in 𝓝[U \ P] z, u w ≤ M) →
    ∀ z ∈ U \ P, u z ≤ 0

end Specs.YeChenExp.PositiveComparison
