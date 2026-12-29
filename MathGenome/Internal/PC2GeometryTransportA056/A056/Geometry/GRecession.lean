import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GRecession
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C01_05
import Mathlib.Analysis.Convex.Topology

open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry

theorem recessionCone_rowPolyhedron : GRecessionSpec.recessionCone_rowPolyhedron.{u} := by
  intro V _ _ ι _ a b h
  obtain ⟨x, hx⟩ := h
  ext v
  constructor
  · intro hv i
    change ⟪a i, v⟫ ≤ 0
    by_contra! hp
    obtain ⟨t, ht⟩ := exists_gt ((b i - ⟪a i, x⟫) / ⟪a i, v⟫)
    have ht0 := (div_nonneg (sub_nonneg.mpr (hx i)) hp.le).trans ht.le
    have hle := hv x hx t ht0 i
    rw [inner_add_right, real_inner_smul_right] at hle
    exact (div_lt_iff₀ hp |>.mp ht).not_ge (le_sub_iff_add_le'.mpr hle)
  · intro hv x hx t ht i
    rw [inner_add_right, real_inner_smul_right]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hv i))).trans (hx i)

theorem lineality_rowPolyhedron : GRecessionSpec.lineality_rowPolyhedron.{u} := by
  intro V _ _ ι _ a b h
  unfold lineality
  rw [recessionCone_rowPolyhedron a b h]
  ext v
  change ((∀ i, ⟪a i, v⟫ ≤ 0) ∧ (∀ i, ⟪a i, -v⟫ ≤ 0)) ↔ ∀ i, ⟪a i, v⟫ = 0
  simp only [inner_neg_right, neg_nonpos, ← forall_and, le_antisymm_iff]

theorem recessionCone_convexHull_add_conicHull :
    GRecessionSpec.recessionCone_convexHull_add_conicHull.{u} := by
  intro V _ _ _ S W hS hn hW
  obtain ⟨x, hx⟩ := hn
  let C := PointedCone.hull ℝ W
  have hxP : x ∈ convexHull ℝ S + (C : Set V) :=
    ⟨x, subset_convexHull ℝ S hx, 0, C.zero_mem, add_zero x⟩
  ext v
  constructor
  · intro hv
    rw [← (isClosed_conicHull W hW).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨R, hR, hbound⟩ := (hS.isCompact_convexHull ℝ).isBounded.exists_pos_norm_le
    obtain ⟨t, ht⟩ := exists_gt ((R + ‖x‖) / ε)
    have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) hε.le) ht
    obtain ⟨q, hq, w, hw, he⟩ := hv x hxP t ht0.le
    refine ⟨t⁻¹ • w, PointedCone.smul_mem C (inv_pos.mpr ht0).le hw, ?_⟩
    have heq : v - t⁻¹ • w = t⁻¹ • (q - x) := by
      calc
        _ = t⁻¹ • (t • v - w) := by rw [smul_sub, inv_smul_smul₀ ht0.ne']
        _ = _ := by
          congr 1
          rw [sub_eq_sub_iff_add_eq_add, add_comm, ← he]
    rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht0).le,
      inv_mul_lt_iff₀ ht0, mul_comm t]
    exact ((norm_sub_le q x).trans (add_le_add_left (hbound q hq) _)).trans_lt
      (by simpa [mul_comm] using (div_lt_iff₀ hε).mp ht)
  · rintro hv _ ⟨q, hq, w, hw, rfl⟩ t ht
    exact ⟨q, hq, w + t • v, C.add_mem hw (PointedCone.smul_mem C ht hv),
      (add_assoc q w _).symm⟩

end A056.Geometry
