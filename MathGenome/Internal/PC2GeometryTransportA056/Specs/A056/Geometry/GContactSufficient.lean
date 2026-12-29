import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids

universe u
namespace A056.Geometry.GContactSufficientSpec

def contact_sufficient : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V), IsFullBody K →
    HasContactDecomposition K →
    ((unitBody V : Set V) ⊆ (K : Set V) →
      IsJohnEllipsoid K (unitBody V) ∧ ∀ F, IsJohnEllipsoid K F → F = (unitBody V : Set V)) ∧
    ((K : Set V) ⊆ (unitBody V : Set V) →
      IsLoewnerEllipsoid K (unitBody V) ∧ ∀ F, IsLoewnerEllipsoid K F → F = (unitBody V : Set V))

end A056.Geometry.GContactSufficientSpec
