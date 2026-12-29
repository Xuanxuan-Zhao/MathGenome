import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_A01
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData

open scoped Pointwise
namespace A056.Geometry.GZonoidDifferenceSpec

def realization {n : ℕ} (f : UnitSphere n → ℝ) (Z : ConvexBody (E n)) : Prop :=
  IsZonoid Z ∧ -(Z : Set (E n)) = (Z : Set (E n)) ∧
  (∀ u : UnitSphere n, bodySupport Z u.val = cosineTransform f u) ∧
  ∀ ε : ℝ, 0 < ε → ∃ (P : ConvexBody (E n)) (m : ℕ) (a : Fin m → E n),
    (P : Set (E n)) = ∑ i, segment ℝ (-(a i)) (a i) ∧
    ∀ u : UnitSphere n, |bodySupport P u.val - cosineTransform f u| < ε

def difference : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n),
    -(K : Set (E n)) = (K : Set (E n)) →
    SphereSmooth (fun u : UnitSphere n => bodySupport K u.val) →
    ∃ (g : UnitSphere n → ℝ) (P M : ConvexBody (E n)),
      SphereSmooth g ∧ SphereEven g ∧
      (∀ u : UnitSphere n, bodySupport K u.val = cosineTransform g u) ∧
      realization (fun v => max (g v) 0) P ∧
      realization (fun v => max (-g v) 0) M ∧ K + M = P

end A056.Geometry.GZonoidDifferenceSpec
