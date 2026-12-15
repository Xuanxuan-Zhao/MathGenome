import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH

open GromovHausdorff
open scoped ENNReal NNReal

universe u v

namespace Specs.Geo05

/-- A strict bound on the compact Gromov–Hausdorff distance gives a whole-space map
with strictly smaller distortion than twice the bound and image dense up to that radius. -/
def ApproximationOfGHDistLt : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {δ : ℝ},
    ghDist X Y < δ →
      ∃ f : X → Y, distortion f < ENNReal.ofReal (2 * δ) ∧
        IsDenseWithin (Real.toNNReal (2 * δ)) Set.univ (Set.range f)

/-- A whole-space approximation at error ε bounds the Gromov–Hausdorff distance by 3ε/2. -/
def GHDistLeOfApproximation : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {ε : ℝ≥0} {f : X → Y},
    IsApproximation ε f → ghDist X Y ≤ 3 * (ε : ℝ) / 2

/-- Whole-space approximation convergence agrees with compact Gromov–Hausdorff convergence. -/
def CompactApproxConvergesIffGH : Prop :=
  ∀ (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    CompactApproxConverges X Y ↔ CompactGHConverges X Y

/-- The diameters of two compact spaces differ by at most twice their Gromov–Hausdorff distance. -/
def AbsDiamSubLeTwoGHDist : Prop :=
  ∀ (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| ≤ 2 * ghDist X Y

end Specs.Geo05
