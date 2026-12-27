import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open Filter Topology ExpandedFA.P1

namespace JointAnalysis.AN07.SeminormMetricSpec

/-- Lean index n denotes the paper's positive index n+1. -/
noncomputable def distance {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : ℕ → Seminorm 𝕜 E) (x y : E) : ℝ :=
  ⨆ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * min 1 (p n (x - y))

def MetricResult : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [t : TopologicalSpace E] (p : ℕ → Seminorm 𝕜 E) (hp : WithSeminorms p),
    Monotone p → (∀ x, x ≠ 0 → ∃ n, p n x ≠ 0) →
    letI := hp.isTopologicalAddGroup
    ∃ m : MetricSpace E, m.toUniformSpace.toTopologicalSpace = t ∧
      m.toUniformSpace = IsTopologicalAddGroup.rightUniformSpace E ∧
      (letI := m
       ∀ x y : E, dist x y = distance p x y ∧ ∀ z : E, dist (x + z) (y + z) = dist x y)

def NetTests : Prop :=
  ∀ {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (p : ℕ → Seminorm 𝕜 E), WithSeminorms p → ∀ u : ι → E,
    (∀ x, Tendsto u atTop (𝓝 x) ↔ ∀ n, Tendsto (fun i => p n (u i - x)) atTop (𝓝 0)) ∧
    (CauchyNet u ↔ ∀ n ε, 0 < ε → ∃ i, ∀ j ≥ i, ∀ k ≥ i, p n (u j - u k) < ε)

end JointAnalysis.AN07.SeminormMetricSpec
