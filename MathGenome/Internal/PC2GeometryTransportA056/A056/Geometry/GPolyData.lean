import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

noncomputable section
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace GPolyData

abbrev rowPolyhedron {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) := A056.Geometry.rowPolyhedron a b

abbrev IsPolyhedron (P : Set V) := A056.Geometry.IsPolyhedron P

abbrev IsPolytope (P : Set V) := A056.Geometry.IsPolytope P

abbrev IsFace (P F : Set V) := A056.Geometry.IsFace P F

abbrev IsEdge (P F : Set V) := A056.Geometry.IsEdge P F

abbrev IsFacet (P F : Set V) := A056.Geometry.IsFacet P F

abbrev activeIndices {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) (x : V) := A056.Geometry.activeIndices a b x

abbrev exposedFace (P : Set V) (u : V) := A056.Geometry.exposedFace P u

abbrev recessionCone (P : Set V) := A056.Geometry.recessionCone P

abbrev lineality (P : Set V) := A056.Geometry.lineality P

abbrev tangentCone (P : Set V) (x : V) := A056.Geometry.tangentCone P x

abbrev normalCone (P : Set V) (x : V) := A056.Geometry.normalCone P x

abbrev IsGeneratorSupport (m : ℕ) (P : Set V) := A056.Geometry.IsGeneratorSupport m P

end GPolyData

theorem isFace_empty (P : Set V) : IsFace P ∅ :=
  ⟨convex_empty, Set.empty_subset _, fun _ _ _ _ _ hz => False.elim hz⟩

theorem isFace_self {P : Set V} (h : Convex ℝ P) : IsFace P P :=
  ⟨h, IsExtreme.rfl⟩

theorem isFace_singleton (P : Set V) (x : V) : IsFace P {x} ↔ x ∈ P.extremePoints ℝ :=
  ⟨fun h => isExtreme_singleton.mp h.2,
    fun h => ⟨convex_singleton x, isExtreme_singleton.mpr h⟩⟩

theorem opposite_rows_iff (a x : V) (b : ℝ) :
    (⟪a, x⟫ ≤ b ∧ ⟪-a, x⟫ ≤ -b) ↔ ⟪a, x⟫ = b := by
  rw [inner_neg_left, neg_le_neg_iff, le_antisymm_iff]

end A056.Geometry
