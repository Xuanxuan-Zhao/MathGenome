import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH

universe u v w

namespace Specs.Geo05

/-- Gromov–Hausdorff convergence of nonempty compact metric spaces admits a
single compact ambient space with Hausdorff convergence of the isometric copies. -/
def CompactRealization : Prop :=
  ∀ (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
    CompactGHConverges X Y → HasCommonCompactRealization.{u, v, w} X Y

end Specs.Geo05
