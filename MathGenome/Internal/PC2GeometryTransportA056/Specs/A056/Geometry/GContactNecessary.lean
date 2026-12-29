import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids

universe u
namespace A056.Geometry.GContactNecessarySpec

def contactNecessary : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V),
    IsJohnEllipsoid K (unitBody V : Set V) ∨ IsLoewnerEllipsoid K (unitBody V : Set V) →
    HasContactDecomposition K

end A056.Geometry.GContactNecessarySpec
