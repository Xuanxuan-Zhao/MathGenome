import Mathlib.Topology.MetricSpace.GromovHausdorff

open scoped Topology

universe u v w

namespace Specs.Geo05

def CompactGHConvergesType :=
  ∀ (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y], Prop

/-- Compact Gromov–Hausdorff convergence of a sequence of nonempty compact metric spaces. -/
def CompactGHConverges (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] : Prop :=
  Filter.Tendsto (fun n => GromovHausdorff.ghDist (X n) Y) Filter.atTop (𝓝 0)

def HasCommonCompactRealizationType :=
  ∀ (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y], Prop

/-- One compact ambient metric space realizes the sequence and its limit by isometries,
with the Hausdorff distances of their ranges tending to zero. -/
def HasCommonCompactRealization (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] : Prop :=
  ∃ (Z : Type (max u v w)) (_ : MetricSpace Z) (_ : CompactSpace Z)
    (f : ∀ n, X n → Z) (g : Y → Z),
    (∀ n, Isometry (f n)) ∧ Isometry g ∧
      Filter.Tendsto (fun n => Metric.hausdorffDist (Set.range (f n)) (Set.range g))
        Filter.atTop (𝓝 0)

end Specs.Geo05
