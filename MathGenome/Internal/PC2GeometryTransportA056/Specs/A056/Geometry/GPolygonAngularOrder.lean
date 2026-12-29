import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolygonArea

open Real Set A056.Geometry.GPolygonArea
namespace A056.Geometry.GPolygonAngularOrder.Spec

def angularOrder : Prop :=
  ∀ S : Set (E 2), S.Finite → 0 ∉ S →
    (∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 < t → t • x = y → x = y) →
    (∀ w : E 2, w ≠ 0 → ∃ x ∈ S, 0 < w 0 * x 1 - w 1 * x 0) →
    ∃ (m : ℕ) (v : Fin m → E 2), BijOn v univ S ∧
      BijOn (fun i => (v i, v (finRotate m i))) univ
        {p : E 2 × E 2 | p.1 ∈ S ∧ p.2 ∈ S ∧
          0 < p.1 0 * p.2 1 - p.1 1 * p.2 0 ∧
          ¬ ∃ z ∈ S, 0 < p.1 0 * z 1 - p.1 1 * z 0 ∧ 0 < z 0 * p.2 1 - z 1 * p.2 0} ∧
      (∀ i, gap v i ∈ Ioo 0 π) ∧ ∑ i, gap v i = 2 * π

end A056.Geometry.GPolygonAngularOrder.Spec
