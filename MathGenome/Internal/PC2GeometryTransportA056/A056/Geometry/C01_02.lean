import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GNearest
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_01
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.RelativeBoundarySupport
import Mathlib.Analysis.InnerProductSpace.Dual

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

theorem nearestPoint_separation :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V}, C.Nonempty → IsClosed C → Convex ℝ C → ∀ z : V,
    (∃! p : V, p ∈ C ∧ ‖z - p‖ = ⨅ x : C, ‖z - x.val‖) ∧
    (∀ p : V, (p ∈ C ∧ ‖z - p‖ = ⨅ x : C, ‖z - x.val‖) ↔
      (p ∈ C ∧ ∀ x ∈ C, ⟪z - p, x - p⟫ ≤ 0)) ∧
    (z ∉ C → ∀ p ∈ C, ‖z - p‖ = (⨅ x : C, ‖z - x.val‖) →
      IsGreatest ((fun x => ⟪z - p, x⟫) '' C) ⟪z - p, p⟫ ∧
      ⟪z - p, z⟫ - sSup ((fun x => ⟪z - p, x⟫) '' C) = ‖z - p‖ ^ 2 ∧
      0 < ‖z - p‖ ^ 2)
  := by
  intro V _ _ _ C hne hc hv z
  exact ⟨existsUnique_nearest hne hc hv z, nearest_iff hv z,
    fun hz _ hp hm => nearest_gap hv hz hp hm⟩

theorem relativeBoundary_unit_support :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V}, C.Nonempty → Convex ℝ C → ∀ q ∈ closure C \ intrinsicInterior ℝ C,
    ∃ u ∈ affineDirection C, ‖u‖ = 1 ∧
      (∀ x ∈ C, ⟪u, x - q⟫ ≤ 0) ∧ ∃ x ∈ C, ⟪u, x - q⟫ < 0 := by
  intro V _ _ _ C hne hv q hq
  have hri : q ∉ intrinsicInterior ℝ (closure C) := by
    rw [relativeInterior_closure C hv hne]
    exact hq.2
  obtain ⟨n, _, hw, y, hy, hs⟩ :=
    VariationalNotes.ConvexGeometry.relativeBoundary_support (closure C)
      hne.closure isClosed_closure hv.closure q hq.1 hri
  let D := (affineSpan ℝ (closure C)).direction
  let v : D := (InnerProductSpace.toDual ℝ D).symm n.toContinuousLinearMap
  have he (x : V) (hx : x ∈ closure C) :
      ⟪(v : V), x - q⟫ = n ⟨x - q, AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hq.1)⟩ := by
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := D)
      (y := n.toContinuousLinearMap) (x := ⟨x - q, AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hq.1)⟩)
  have hneg : ⟪(v : V), y - q⟫ < 0 := (he y hy).trans_lt hs
  have hn : (v : V) ≠ 0 := by
    intro h
    simp [h] at hneg
  have hspan : affineSpan ℝ (closure C) ≤ affineSpan ℝ C :=
    affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ C)
      ((affineSpan ℝ C).isClosed_direction_iff.mp
        (affineSpan ℝ C).direction.closed_of_finiteDimensional))
  have hpos := inv_pos.mpr (norm_pos_iff.mpr hn)
  refine ⟨‖(v : V)‖⁻¹ • (v : V), (affineDirection C).smul_mem _
    (AffineSubspace.direction_le hspan v.property), norm_smul_inv_norm (𝕜 := ℝ) hn, ?_, ?_⟩
  · intro x hx
    rw [real_inner_smul_left, he x (subset_closure hx)]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (hw x (subset_closure hx))
  · have hopen : IsOpen {x : V | ⟪(v : V), x - q⟫ < 0} :=
      isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
    obtain ⟨x, hx, hxC⟩ := mem_closure_iff.mp hy _ hopen hneg
    refine ⟨x, hxC, ?_⟩
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg hpos hx

end A056.Geometry
