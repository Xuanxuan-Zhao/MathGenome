import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open Filter Topology

namespace FourVolumes.EQ01.Specs

/-- EQ01-D03-12, projection step. Completeness of the subspaces expresses
closedness. Weak convergence is tested against every continuous linear functional. -/
def moscoProjection : Prop :=
  ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (V : ℕ → Submodule 𝕜 H) (W : Submodule 𝕜 H)
    [∀ n, CompleteSpace (V n)] [CompleteSpace W],
    (∀ w ∈ W, ∃ u : ℕ → H, (∀ n, u n ∈ V n) ∧ Tendsto u atTop (𝓝 w)) →
    (∀ (s : ℕ → ℕ), StrictMono s → ∀ (u : ℕ → H), (∀ n, u n ∈ V (s n)) →
      ∀ w : H, (∀ f : H →L[𝕜] 𝕜, Tendsto (fun n => f (u n)) atTop (𝓝 (f w))) → w ∈ W) →
    ∀ x : H, Tendsto (fun n => (V n).starProjection x) atTop (𝓝 (W.starProjection x))

end FourVolumes.EQ01.Specs
