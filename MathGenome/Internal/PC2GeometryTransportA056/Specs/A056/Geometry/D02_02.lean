import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids

universe u
namespace A056.Geometry.D02_02Spec

def john_loewner : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V), IsFullBody K →
    (∃! Q : Set V, IsJohnEllipsoid K Q) ∧
    (∃! Q : Set V, IsLoewnerEllipsoid K Q) ∧
    ((unitBody V : Set V) ⊆ (K : Set V) →
      (IsJohnEllipsoid K (unitBody V) ↔ HasContactDecomposition K)) ∧
    ((K : Set V) ⊆ (unitBody V : Set V) →
      (IsLoewnerEllipsoid K (unitBody V) ↔ HasContactDecomposition K))

end A056.Geometry.D02_02Spec
