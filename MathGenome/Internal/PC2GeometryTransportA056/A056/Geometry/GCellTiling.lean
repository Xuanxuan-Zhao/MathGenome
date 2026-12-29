import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCellTiling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVoronoi
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAttainMinima
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyRows
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Filter Topology EuclideanGeometry
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry.GCellTiling
open GLattice
variable {n : ℕ} (B : E n ≃ₗ[ℝ] E n)

theorem comparison (x v : E n) : ‖x‖ ≤ ‖x - v‖ ↔ ⟪v, x⟫ ≤ ‖v‖ ^ 2 / 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, real_inner_comm x v]
  constructor <;> intro h <;> linarith

private theorem polyhedral (S : Set (E n)) (hf : S.Finite) :
    IsPolyhedron {x | ∀ v ∈ S, ‖x‖ ≤ ‖x - v‖} := by
    let := hf.fintype
    refine ⟨↥S, inferInstance, Subtype.val, fun v => ‖v.val‖ ^ 2 / 2, ?_⟩
    ext x
    exact ⟨fun hx v => (comparison _ _).mp (hx _ v.property),
      fun hx v hv => (comparison _ _).mpr (hx ⟨v,hv⟩)⟩

theorem finite_comparisons :
    ∃ S : Set (E n), S.Finite ∧
      voronoiCell (lattice B) = {x | ∀ v ∈ S, ‖x‖ ≤ ‖x - v‖} ∧
      Bornology.IsBounded (voronoiCell (lattice B)) := by
  have hc : Bornology.IsBounded (cell B) := by
    rw [cell_eq_fundamentalDomain]
    exact ZSpan.fundamentalDomain_isBounded _
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hc
  have bound (x : E n) (hx : x ∈ voronoiCell (lattice B)) : ‖x‖ ≤ C := by
    obtain ⟨v,hv,_⟩ := cell_partition B x
    exact (hx _ v.property).trans (hC _ hv)
  obtain ⟨R,hR⟩ := exists_gt (max C 0)
  obtain ⟨hCR,hpos⟩ := max_lt_iff.mp hR
  let S := Metric.closedBall (0 : E n) (2 * R) ∩ (lattice B : Set (E n))
  have hf : S.Finite := lattice_finite_inter B (Metric.isBounded_closedBall)
  let P := {x : E n | ∀ v ∈ S, ‖x‖ ≤ ‖x - v‖}
  have hp : IsPolyhedron P := polyhedral S hf
  have local_eq (x : E n) (hx : x ∈ P) (hr : ‖x‖ ≤ R) : x ∈ voronoiCell (lattice B) := by
    intro v hv
    by_cases h : ‖v‖ ≤ 2 * R
    · exact hx v ⟨by simpa [Metric.mem_closedBall] using h, hv⟩
    have ht := norm_sub_norm_le v x
    rw [norm_sub_rev] at ht
    linarith
  refine ⟨S,hf,?_,isBounded_iff_forall_norm_le.mpr ⟨C,bound⟩⟩
  change voronoiCell (lattice B) = P
  refine Subset.antisymm (fun x hx v hv => hx v hv.2) ?_
  intro x hx
  apply local_eq x hx
  by_contra! h
  have h0 : (0 : E n) ∈ P := fun v _ => by simp
  have ht : R / ‖x‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hpos.le (norm_nonneg _), (div_le_one (hpos.trans h)).mpr h.le⟩
  have he : ‖(R / ‖x‖) • x‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, div_mul_cancel₀ _ (hpos.trans h).ne']
  have hh := bound _ (local_eq _ (hp.convex.smul_mem_of_zero_mem h0 hx ht) he.le)
  linarith

theorem shape (B : E n ≃ₗ[ℝ] E n) :
    let V := voronoiCell (lattice B)
    IsPolytope V ∧ IsCompact V ∧ Convex ℝ V ∧ (0 : E n) ∈ interior V := by
  obtain ⟨S,hf,he,hb⟩ := finite_comparisons B
  have hp : IsPolyhedron (voronoiCell (lattice B)) := by
    rw [he]
    exact polyhedral S hf
  refine ⟨⟨hp,hb⟩,Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.isClosed,hb⟩,hp.convex,?_⟩
  rw [he, mem_interior_iff_mem_nhds]
  change ∀ᶠ x in 𝓝 (0 : E n), ∀ v ∈ S, ‖x‖ ≤ ‖x - v‖
  rw [hf.eventually_all]
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  have h : ∀ᶠ x in 𝓝 (0 : E n), ‖x‖ < ‖x - v‖ :=
    (isOpen_lt continuous_norm (continuous_id.sub continuous_const).norm).mem_nhds
      (show ‖(0 : E n)‖ < ‖0 - v‖ by simpa using norm_pos_iff.mpr hv)
  exact h.mono fun _ hx => hx.le

theorem nearest (x : E n) :
    ∃ v : lattice B, ∀ w : lattice B, ‖x - v.val‖ ≤ ‖x - w.val‖ := by
  let S := Metric.closedBall x ‖x‖ ∩ (lattice B : Set (E n))
  have hf : S.Finite := lattice_finite_inter B Metric.isBounded_closedBall
  have h0 : (0 : E n) ∈ S := ⟨by simp, (lattice B).zero_mem⟩
  obtain ⟨v,hv,hm⟩ := hf.isCompact.exists_isMinOn ⟨0,h0⟩
    (show ContinuousOn (fun y => ‖x - y‖) S from
      (continuous_const.sub continuous_id).norm.continuousOn)
  refine ⟨⟨v,hv.2⟩,fun w => ?_⟩
  by_cases h : ‖x - w.val‖ ≤ ‖x‖
  · exact hm (show w.val ∈ S from ⟨by rw [Metric.mem_closedBall, dist_comm,dist_eq_norm]; exact h,
      w.property⟩)
  have hmin : ‖x - v‖ ≤ ‖x - 0‖ := hm h0
  rw [sub_zero] at hmin
  exact hmin.trans (le_of_not_ge h)

theorem mem_translate_iff (x : E n) (v : lattice B) :
    x - v.val ∈ voronoiCell (lattice B) ↔ ∀ w : lattice B, ‖x - v.val‖ ≤ ‖x - w.val‖ := by
  constructor
  · intro hx w
    have h := hx _ ((lattice B).sub_mem w.property v.property)
    rwa [sub_sub_sub_cancel_right] at h
  · intro hx u hu
    have h := hx (v + ⟨u,hu⟩)
    change ‖x - v.val‖ ≤ ‖x - (v.val + u)‖ at h
    rwa [← sub_sub] at h

theorem tiling (B : E n ≃ₗ[ℝ] E n) :
    let T := fun v : lattice B => {x : E n | x - v.val ∈ voronoiCell (lattice B)}
    (⋃ v, T v) = Set.univ ∧
    (Pairwise fun v w => Disjoint (interior (T v)) (interior (T w))) ∧
    ∀ v w, v ≠ w → T v ∩ T w ⊆ {x | ‖x - v.val‖ = ‖x - w.val‖} ∧
      euclideanVolume n (T v ∩ T w) = 0 := by
  intro T
  have overlap (v w : lattice B) (hne : v ≠ w) :
      T v ∩ T w ⊆ {x | ‖x - v.val‖ = ‖x - w.val‖} ∧
      euclideanVolume n (T v ∩ T w) = 0 := by
    have sub : T v ∩ T w ⊆ {x | ‖x - v.val‖ = ‖x - w.val‖} := fun x hx =>
      le_antisymm ((mem_translate_iff B x v).mp hx.1 w) ((mem_translate_iff B x w).mp hx.2 v)
    refine ⟨sub,measure_mono_null ?_ (Measure.addHaar_affineSubspace _
      (AffineSubspace.perpBisector v.val w.val)
      (fun h => hne (Subtype.ext (AffineSubspace.perpBisector_eq_top.mp h))))⟩
    intro x hx
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (by
      rw [dist_eq_norm,dist_eq_norm]; exact sub hx)
  refine ⟨eq_univ_of_forall ?_,?_,overlap⟩
  · intro x
    obtain ⟨v,hv⟩ := nearest B x
    exact mem_iUnion.mpr ⟨v,(mem_translate_iff B x v).mpr hv⟩
  · intro v w hne
    rw [Set.disjoint_left]
    intro x hx hy
    have hpos := (isOpen_interior.inter isOpen_interior).measure_pos (euclideanVolume n)
      ⟨x,hx,hy⟩
    exact hpos.ne' (measure_mono_null (inter_subset_inter interior_subset interior_subset)
      (overlap v w hne).2)

theorem fundamental (B : E n ≃ₗ[ℝ] E n) :
    IsAddFundamentalDomain (lattice B).toAddSubgroup (voronoiCell (lattice B))
      (euclideanVolume n) := by
  refine ⟨(shape B).2.1.measurableSet.nullMeasurableSet, Eventually.of_forall ?_,?_⟩
  · intro x
    obtain ⟨v,hv⟩ := nearest B x
    refine ⟨-v,?_⟩
    change -v.val + x ∈ voronoiCell (lattice B)
    rw [add_comm, ← sub_eq_add_neg]
    exact (mem_translate_iff B x v).mpr hv
  · intro v w hne
    apply measure_mono_null _ ((tiling B).2.2 v w hne).2
    intro x hx
    have aux (u : (lattice B).toAddSubgroup) (hu : x ∈ u +ᵥ voronoiCell (lattice B)) :
        x - u.val ∈ voronoiCell (lattice B) := by
      rw [sub_eq_add_neg,add_comm]
      exact mem_vadd_set_iff_neg_vadd_mem.mp hu
    exact ⟨aux v hx.1,aux w hx.2⟩

theorem volume_eq (B : E n ≃ₗ[ℝ] E n) :
    euclideanVolume n (voronoiCell (lattice B)) = covolume B := by
  letI : Countable (lattice B).toAddSubgroup := lattice_countable B
  exact (fundamental B).measure_eq (cell_isAddFundamentalDomain B)

end A056.Geometry.GCellTiling
