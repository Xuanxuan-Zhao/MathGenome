import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids

open MeasureTheory
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GEllipsoidExistSpec

def positiveParam : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {z : V} {Q : Set V}, IsEllipsoidAt z Q →
    (∃ T : V ≃ₗ[ℝ] V, (∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) ∧
      (∀ x, x ≠ 0 → 0 < ⟪T x, x⟫) ∧ Q = (fun x => z + T x) '' (unitBody V : Set V)) ∧
    (∃ (T : V ≃ₗ[ℝ] V) (b : V), (∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) ∧
      (∀ x, x ≠ 0 → 0 < ⟪T x, x⟫) ∧ Q = {x | ‖T x + b‖ ≤ 1})

def exists_extremal : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V), IsFullBody K →
    (∃ Q, IsJohnEllipsoid K Q) ∧ (∃ Q, IsLoewnerEllipsoid K Q)

def affine_transport : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K L : ConvexBody V) (z : V) (T : V ≃ₗ[ℝ] V)
    (Q : Set V), (L : Set V) = (fun x => z + T x) '' (K : Set V) →
    (IsJohnEllipsoid K Q ↔ IsJohnEllipsoid L ((fun x => z + T x) '' Q)) ∧
    (IsLoewnerEllipsoid K Q ↔ IsLoewnerEllipsoid L ((fun x => z + T x) '' Q))

end A056.Geometry.GEllipsoidExistSpec
