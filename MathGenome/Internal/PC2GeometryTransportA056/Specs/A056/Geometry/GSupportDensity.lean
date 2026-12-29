import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

universe u
namespace A056.Geometry.GSupportDensitySpec

def dense_support_span : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    2 ≤ Module.finrank ℝ V →
    Dense (↑(Submodule.span ℝ
      {f : C(Metric.sphere (0 : V) 1, ℝ) | ∃ K : ConvexBody V,
        ∀ x, f x = bodySupport K x.val}) : Set C(Metric.sphere (0 : V) 1, ℝ))

end A056.Geometry.GSupportDensitySpec
