import Mathlib.Topology.MetricSpace.HausdorffDistance

universe u

namespace Specs.Geo05

/-- Pairwise isometric realizations with Hausdorff distances tending to zero
admit a common compact realization preserving the prescribed cross distances. -/
def CompactGluing : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : ℕ → Type u} [∀ n, MetricSpace (Y n)] [∀ n, CompactSpace (Y n)]
    [∀ n, Nonempty (Y n)]
    {Z : ℕ → Type u} [∀ n, MetricSpace (Z n)]
    (f : ∀ n, Y n → Z n) (e : ∀ n, X → Z n),
    (∀ n, Isometry (f n)) → (∀ n, Isometry (e n)) →
    Filter.Tendsto (fun n => Metric.hausdorffDist (Set.range (f n)) (Set.range (e n)))
      Filter.atTop (nhds 0) →
    ∃ (W : Type u) (mW : MetricSpace W),
      letI := mW
      ∃ (_ : CompactSpace W) (F : ∀ n, Y n → W) (E : X → W),
        (∀ n, Isometry (F n)) ∧ Isometry E ∧
        (∀ n (y : Y n) (x : X), dist (F n y) (E x) = dist (f n y) (e n x)) ∧
        Filter.Tendsto (fun n => Metric.hausdorffDist (Set.range (F n)) (Set.range E))
          Filter.atTop (nhds 0)

end Specs.Geo05
