import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GNearestSpec

def existsUnique_nearest : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V}, C.Nonempty → IsClosed C → Convex ℝ C → ∀ z : V,
    ∃! p : V, p ∈ C ∧ ‖z - p‖ = ⨅ x : C, ‖z - x.val‖

def nearest_iff : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : Set V}, Convex ℝ C → ∀ z p : V,
    (p ∈ C ∧ ‖z - p‖ = ⨅ x : C, ‖z - x.val‖) ↔
    (p ∈ C ∧ ∀ x ∈ C, ⟪z - p, x - p⟫ ≤ 0)

def nearest_gap : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : Set V}, Convex ℝ C → ∀ {z p : V}, z ∉ C → p ∈ C →
    ‖z - p‖ = (⨅ x : C, ‖z - x.val‖) →
    IsGreatest ((fun x => ⟪z - p, x⟫) '' C) ⟪z - p, p⟫ ∧
    ⟪z - p, z⟫ - sSup ((fun x => ⟪z - p, x⟫) '' C) = ‖z - p‖ ^ 2 ∧
    0 < ‖z - p‖ ^ 2

end A056.Geometry.GNearestSpec
