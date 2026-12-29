import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

universe u
namespace A056.Geometry.GBlaschkeSpec

def isCompact_bodies_closedBall : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (c : V) (r : ℝ), IsCompact {K : ConvexBody V | (K : Set V) ⊆ Metric.closedBall c r}

end A056.Geometry.GBlaschkeSpec
