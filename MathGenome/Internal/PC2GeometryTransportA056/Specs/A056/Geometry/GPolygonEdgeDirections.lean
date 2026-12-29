import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolygonArea

namespace A056.Geometry.GPolygonEdgeDirections.Spec

def directions : Prop :=
  ∀ P : Set (E 2), IsPolytope P → 0 ∈ interior P →
    let S := P.extremePoints ℝ
    S.Finite ∧ 0 ∉ S ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 < t → t • x = y → x = y) ∧
    (∀ w : E 2, w ≠ 0 → ∃ x ∈ S, 0 < w 0 * x 1 - w 1 * x 0) ∧
    Set.BijOn (fun p : E 2 × E 2 => segment ℝ p.1 p.2)
      {p | p.1 ∈ S ∧ p.2 ∈ S ∧ 0 < p.1 0 * p.2 1 - p.1 1 * p.2 0 ∧
        ¬ ∃ z ∈ S, 0 < p.1 0 * z 1 - p.1 1 * z 0 ∧ 0 < z 0 * p.2 1 - z 1 * p.2 0}
      {F | IsEdge P F}

end A056.Geometry.GPolygonEdgeDirections.Spec
