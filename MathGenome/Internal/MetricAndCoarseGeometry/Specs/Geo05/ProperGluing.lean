import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace

universe u

namespace Specs.Geo05

open Filter Metric
open scoped Topology

/-- The common proper realization of a sequence of pairwise realizations with
basepoints converging and with local, uniform approximation in both directions. -/
def ProperGluing : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X]
    {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)] [∀ n, ProperSpace (Y n)]
    {Z : ℕ → Type u} [∀ n, MetricSpace (Z n)]
    (o : X) (p : ∀ n, Y n) (e : ∀ n, X → Z n) (f : ∀ n, Y n → Z n),
    (∀ n, Isometry (e n)) → (∀ n, Isometry (f n)) →
    Tendsto (fun n => dist (f n (p n)) (e n o)) atTop (𝓝 0) →
    (∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      (∀ y ∈ closedBall (p n) R, ∃ x : X, dist (f n y) (e n x) < ε) ∧
      (∀ x ∈ closedBall o R, ∃ y : Y n, dist (e n x) (f n y) < ε)) →
    ∃ (W : Type u) (mW : MetricSpace W),
      letI := mW
      ∃ (_ : ProperSpace W) (i : X → W) (j : ∀ n, Y n → W),
        Isometry i ∧ (∀ n, Isometry (j n)) ∧
        ∀ n y x, dist (j n y) (i x) = dist (f n y) (e n x)

end Specs.Geo05
