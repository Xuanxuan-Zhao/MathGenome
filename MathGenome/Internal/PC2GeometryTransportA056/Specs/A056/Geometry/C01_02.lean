import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.C01_02Spec

def nearestPoint_separation : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V}, C.Nonempty → IsClosed C → Convex ℝ C → ∀ z : V,
    (∃! p : V, p ∈ C ∧ ‖z - p‖ = ⨅ x : C, ‖z - x.val‖) ∧
    (∀ p : V, (p ∈ C ∧ ‖z - p‖ = ⨅ x : C, ‖z - x.val‖) ↔
      (p ∈ C ∧ ∀ x ∈ C, ⟪z - p, x - p⟫ ≤ 0)) ∧
    (z ∉ C → ∀ p ∈ C, ‖z - p‖ = (⨅ x : C, ‖z - x.val‖) →
      IsGreatest ((fun x => ⟪z - p, x⟫) '' C) ⟪z - p, p⟫ ∧
      ⟪z - p, z⟫ - sSup ((fun x => ⟪z - p, x⟫) '' C) = ‖z - p‖ ^ 2 ∧
      0 < ‖z - p‖ ^ 2)

def relativeBoundary_unit_support : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V}, C.Nonempty → Convex ℝ C → ∀ q ∈ closure C \ intrinsicInterior ℝ C,
    ∃ u ∈ affineDirection C, ‖u‖ = 1 ∧
      (∀ x ∈ C, ⟪u, x - q⟫ ≤ 0) ∧ ∃ x ∈ C, ⟪u, x - q⟫ < 0

end A056.Geometry.C01_02Spec
