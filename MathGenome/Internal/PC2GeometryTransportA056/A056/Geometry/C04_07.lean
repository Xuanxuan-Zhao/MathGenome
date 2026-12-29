import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSurfaceVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBoundaryArea
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal
namespace A056.Geometry
open private full_dir normals_inj from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSumFacets
open private facet_cover facet_overlap from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBoundaryArea
open private perp_dim from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_04

section
variable {m : ℕ}
local notation "V" => E (m+1)

private lemma face_area (K : ConvexBody V) (w : V) (hw : ‖w‖ = 1) :
    volume (translatedFace K w hw) = H (m : ℝ) (supportFace K w) := by
  let D := (ℝ ∙ w)ᗮ
  let S := translatedFace K w hw
  let e := (stdOrthonormalBasis ℝ D).repr
  have hd : Module.finrank ℝ D = m := Nat.add_right_cancel
    ((perp_dim w hw).trans (by simp [E]))
  have he : H (Module.finrank ℝ D) (e '' S) = volume S := by
    rw [H_eq_euclideanVolume]
    change volume (e '' S) = volume S
    have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [← e.measurePreserving.map_eq, emb.map_apply, preimage_image_eq _ e.injective]
  have hs : H (m : ℝ) S = volume S := by
    have eq : H (Module.finrank ℝ D) S = H (Module.finrank ℝ D) (e '' S) := by
      unfold H
      rw [Measure.smul_apply, Measure.smul_apply,
        e.isometry.hausdorffMeasure_image (Or.inl (by positivity))]
    exact (congrArg (fun d : ℕ => H (d : ℝ) S) hd.symm).trans (eq.trans he)
  have ht : Isometry (fun x : V => x - bodySupport K w • w) := by
    simpa only [sub_eq_add_neg] using isometry_add_right (-(bodySupport K w • w))
  change volume S = _
  rw [← hs]
  have hi := D.subtypeₗᵢ.isometry.hausdorffMeasure_image (d := (m : ℝ))
    (Or.inl (by positivity)) S
  change Measure.hausdorffMeasure (m : ℝ) (Subtype.val '' translatedFace K w hw) = _ at hi
  rw [translatedFace_image, ht.hausdorffMeasure_image (Or.inl (by positivity))] at hi
  unfold H
  rw [Measure.smul_apply, Measure.smul_apply, hi]

private lemma normal_cover (K : ConvexBody V) (hp : IsPolytope (K : Set V))
    (hi : (interior (K : Set V)).Nonempty) :
    frontier (K : Set V) = ⋃ w : facetNormals K, supportFace K w := by
  have hd := full_dir hi
  have ht := K.convex.interior_nonempty_iff_affineSpan_eq_top.mp hi
  have : Finite (facetNormals K) := (facetNormals_finite hp hd).to_subtype
  apply Subset.antisymm
  · intro x hx
    have hxK := K.isCompact.isClosed.closure_eq ▸ (frontier_subset_closure hx :
      x ∈ closure (K : Set V))
    by_contra hn
    have hs : x ∈ ⋂ w : facetNormals K, {y : V | ⟪y,w.val⟫ < bodySupport K w} := by
      apply mem_iInter.mpr
      intro w
      exact (inner_le_bodySupport hxK w.val).lt_of_ne fun he =>
        hn (mem_iUnion.mpr ⟨w,hxK,he⟩)
    apply hx.2
    refine interior_maximal ?_ (isOpen_iInter_of_finite fun w =>
      isOpen_lt (continuous_id.inner continuous_const) continuous_const) hs
    intro y hy
    exact mem_of_facetNormals hp hd fun w hw => le_of_lt (mem_iInter.mp hy ⟨w,hw⟩)
  · rw [facet_cover hp.1 ht]
    exact iUnion_subset fun w => subset_iUnion (fun F : {F // IsFacet (K : Set V) F} =>
      F.val) ⟨_,w.property.2⟩

private lemma poly_mass (hm : 1 ≤ m) (K : ConvexBody V) (hp : IsPolytope (K : Set V))
    (hi : (interior (K : Set V)).Nonempty) :
    (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1)) univ =
      H (m : ℝ) (frontier (K : Set V)) := by
  classical
  have hd := full_dir hi
  have ht := K.convex.interior_nonempty_iff_affineSpan_eq_top.mp hi
  let : Fintype (facetNormals K) := (facetNormals_finite hp hd).fintype
  have hb : H (m : ℝ) (frontier (K : Set V)) < ∞ :=
    boundary_area_lt_top (by omega) K hi
  rw [normal_cover K hp hi] at hb ⊢
  rw [surface_poly (by simp [E]) hm K hp hi, finsum_eq_sum_of_fintype,
    Measure.finsetSum_apply, measure_iUnion₀]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hlt : H (m : ℝ) (supportFace K w) < ∞ :=
      lt_of_le_of_lt (measure_mono (subset_iUnion (fun v : facetNormals K => supportFace K v) w)) hb
    simp [Measure.smul_apply, Measure.real, face_area, ENNReal.ofReal_toReal hlt.ne]
  · intro w v h
    exact facet_overlap ht w.property.2 v.property.2
      (fun e => h (Subtype.ext (normals_inj hd w.property v.property e)))
  · exact fun w => (face_polyhedral hp.1 w.property.2.1).isClosed.measurableSet.nullMeasurableSet

end

theorem surface_boundary : C04_07Spec.surface_boundary := by
  intro m hm K hi
  obtain ⟨P,hP,tP⟩ := exists_polytopes_withInterior K
  have tc := (continuous_mixedAreaMeasure (V := E (m+1)) (by simp [E]) hm).comp
    (show Continuous (fun L : ConvexBody (E (m+1)) => fun _ : Fin m => L) from
      continuous_pi fun _ => continuous_id)
  have tm := ((ENNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp tc)).tendsto K).comp tP
  simp only [Function.comp_def, FiniteMeasure.ennreal_mass] at tm
  exact tendsto_nhds_unique_of_eventuallyEq tm
    ((continuousAt_boundary_area (by omega) K hi).tendsto.comp tP)
    (Eventually.of_forall fun i => poly_mass hm (P i) (hP i).1 (hP i).2)

theorem mixed_area_and_variation : C04_07Spec.mixed_area_and_variation :=
  ⟨mixedAreaMeasure_iff, continuous_mixedAreaMeasure, mixedAreaMeasure_symmetric,
   mixedAreaMeasure_add, mixedAreaMeasure_smul, mixedAreaMeasure_translate,
   mixedAreaMeasure_orthogonal, mixedAreaMeasure_centroid, surface_firstVariation,
   surface_mass, surface_poly, surface_boundary⟩

end A056.Geometry
