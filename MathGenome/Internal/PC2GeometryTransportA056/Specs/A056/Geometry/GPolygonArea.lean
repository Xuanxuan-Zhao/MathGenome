import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacets
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section
open MeasureTheory Real
namespace A056.Geometry.GPolygonArea

def gap {m : ℕ} (v : Fin m → E 2) (i : Fin m) : ℝ :=
  InnerProductGeometry.angle (v i) (v (finRotate m i))

def sector {m : ℕ} (v : Fin m → E 2) (i : Fin m) : Set (E 2) :=
  convexHull ℝ {0, v i, v (finRotate m i)}

structure Cycle (P : Set (E 2)) {m : ℕ} (v : Fin m → E 2) : Prop where
  three : 3 ≤ m
  vertices : Set.BijOn v Set.univ (P.extremePoints ℝ)
  edges : Set.BijOn (fun i => segment ℝ (v i) (v (finRotate m i))) Set.univ
    {F | IsEdge P F}
  angles : ∀ i, gap v i ∈ Set.Ioo 0 π
  total : ∑ i, gap v i = 2 * π
  cover : (⋃ i, sector v i) = P
  faces : ∀ i j, i ≠ j → sector v i ∩ sector v j ⊆
    segment ℝ 0 (v i) ∪ segment ℝ 0 (v (finRotate m i))

def RegularHexagon (P : Set (E 2)) (R : ℝ) : Prop :=
  ∃ v : Fin 6 → E 2, Cycle P v ∧ ∀ i, ‖v i‖ = R ∧ gap v i = π / 3

namespace Spec

def cyclic : Prop :=
  ∀ P : Set (E 2), IsPolytope P → 0 ∈ interior P → ∃ (m : ℕ) (v : Fin m → E 2), Cycle P v

def area : Prop :=
  ∀ (P : Set (E 2)) (R : ℝ), IsPolytope P → 0 ∈ interior P →
    Set.ncard {F | IsEdge P F} ≤ 6 → (∀ x ∈ P, ‖x‖ ≤ R) →
    volume.real P ≤ 3 * √3 / 2 * R ^ 2 ∧
    (volume.real P = 3 * √3 / 2 * R ^ 2 ↔ RegularHexagon P R)

end Spec
end A056.Geometry.GPolygonArea
