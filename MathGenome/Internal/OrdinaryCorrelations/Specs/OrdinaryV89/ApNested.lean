import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace OrdinaryV89.ApNested.Specs

open Filter
open scoped Topology

universe u v

/-- Squared distance between the projections onto two comparable closed subspaces. -/
def NestedProjectionDistance : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (U V : ClosedSubmodule 𝕜 E) (x : E),
    (U ≤ V ∨ V ≤ U) →
      ‖V.toSubmodule.starProjection x - U.toSubmodule.starProjection x‖ ^ 2 =
        |‖V.toSubmodule.starProjection x‖ ^ 2 - ‖U.toSubmodule.starProjection x‖ ^ 2|

/-- The closed supremum of an increasing sequence has carrier the closure of the union. -/
def IncreasingSupCarrier : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (V : ℕ → ClosedSubmodule 𝕜 E), Monotone V →
      ((⨆ n, V n : ClosedSubmodule 𝕜 E) : Set E) = closure (⋃ n, (V n : Set E))

/-- Norm convergence of projections onto increasing closed subspaces. -/
def IncreasingProjectionLimit : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (V : ℕ → ClosedSubmodule 𝕜 E), Monotone V → ∀ x : E,
      Tendsto (fun n => (V n).toSubmodule.starProjection x) atTop
        (𝓝 ((⨆ n, V n : ClosedSubmodule 𝕜 E).toSubmodule.starProjection x))

/-- Norm convergence of projections onto decreasing closed subspaces to projection onto
their intersection, represented by the closed infimum. -/
def DecreasingProjectionLimit : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (V : ℕ → ClosedSubmodule 𝕜 E), Antitone V → ∀ x : E,
      Tendsto (fun n => (V n).toSubmodule.starProjection x) atTop
        (𝓝 ((⨅ n, V n : ClosedSubmodule 𝕜 E).toSubmodule.starProjection x))

end OrdinaryV89.ApNested.Specs
