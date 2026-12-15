import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import Mathlib.Topology.MetricSpace.Isometry

namespace Specs.Geo05

universe u v w

/-- Two proper pointed limits of the same sequence of pointed proper metric
spaces are isometric by an isometry that carries one basepoint to the other. -/
def exists_pointed_isometry_of_converges : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} {Z : Type w}
    [∀ i, MetricSpace (X i)] [MetricSpace Y] [MetricSpace Z]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] [ProperSpace Z]
    {o : ∀ i, X i} {p : Y} {q : Z},
    PointedApproxConverges X Y o p → PointedApproxConverges X Z o q →
      ∃ e : Y ≃ᵢ Z, e p = q

end Specs.Geo05
