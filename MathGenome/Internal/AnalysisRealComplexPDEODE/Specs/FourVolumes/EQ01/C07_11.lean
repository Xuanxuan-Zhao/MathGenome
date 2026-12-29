import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_01
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace FourVolumes.EQ01.C07_11.Spec
open FourVolumes.EQ01.Forms.Spec Filter Topology
universe u v w

/-- EQ01-C07-11. The best error is the infimum of distances to the subspace. -/
def Galerkin : Prop :=
  ∀ (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] (a : Form 𝕜 V V) (α M : ℝ),
    0 < α → (∀ x : V, α * ‖x‖ ^ 2 ≤ RCLike.re (a x x)) → HasBound a M →
    ∀ f : Antidual 𝕜 V, ∃ x : V, a x = f ∧ (∀ y, a y = f → y = x) ∧
      (∀ K : Submodule 𝕜 V, IsClosed (K : Set V) →
        (∃! z : K, ∀ t : K, a z t = f t) ∧
        ∀ z : K, (∀ t : K, a z t = f t) →
          (∀ t : K, a (x - z) t = 0) ∧
          ‖x - z‖ ≤ M / α * Metric.infDist x (K : Set V)) ∧
      ∀ (ι : Type w) (K : ι → Submodule 𝕜 V), (∀ i, IsClosed (K i : Set V)) →
        ∀ z : ∀ i, K i, (∀ i, ∀ t : K i, a (z i) t = f t) →
          (∀ l : Filter ι, Tendsto (fun i => (z i : V)) l (𝓝 x) ↔
            Tendsto (fun i => Metric.infDist x (K i : Set V)) l (𝓝 0)) ∧
          (∀ [Preorder ι], Monotone K → Dense (⋃ i, (K i : Set V)) →
            Tendsto (fun i => (z i : V)) atTop (𝓝 x))

end FourVolumes.EQ01.C07_11.Spec
