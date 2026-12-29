import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Span
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOrthogonalSlices
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSectionProfile

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology
namespace A056.Geometry
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem interior_height (K : ConvexBody V) (hi : (interior (K : Set V)).Nonempty)
    (u : V) (hu : ‖u‖ = 1) (t : ℝ)
    (ht : t ∈ Ioo (-bodySupport K (-u)) (bodySupport K u)) :
    ∃ x : (ℝ ∙ u)ᗮ, t • u + (x : V) ∈ interior (K : Set V) := by
  let L := innerSL ℝ u
  have h : (fun x : V => L x) '' (K : Set V) ⊆ closure (L '' interior (K : Set V)) := by
    have hc := image_closure_subset_closure_image (s := interior (K : Set V)) L.continuous
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hi,
      K.isCompact.isClosed.closure_eq] at hc
    exact hc
  have ht' : t ∈ L '' interior (K : Set V) := by
    apply (K.convex.interior.linear_image L.toLinearMap).Ioo_subset_of_mem_closure
      (h ?_) (h ?_) ht
    · obtain ⟨y, hy, he⟩ := (support_max K (-u)).1
      refine ⟨y, hy, ?_⟩
      change ⟪u,y⟫ = _
      change ⟪y,-u⟫ = _ at he
      rw [← he, inner_neg_right, neg_neg, real_inner_comm]
    · obtain ⟨y, hy, he⟩ := (support_max K u).1
      exact ⟨y, hy, (real_inner_comm _ _).trans he⟩
  obtain ⟨y, hy, he⟩ := ht'
  change ⟪u,y⟫ = t at he
  have hm : y - t • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, he]
    ring
  exact ⟨⟨_, hm⟩, by simpa using hy⟩

private theorem lift_interior {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : ConvexBody V) (A : W →ᵃ[ℝ] V) {x y : W}
    (hx : A x ∈ interior (K : Set V)) (hy : y ∈ interior (A ⁻¹' (K : Set V))) :
    A y ∈ interior (K : Set V) := by
  have h := AffineMap.lineMap_apply_one (k := ℝ) x y
  obtain ⟨r, hr, hr'⟩ := (AffineMap.lineMap_continuous.tendsto' _ _ h).eventually_mem
    (mem_interior_iff_mem_nhds.mp hy) |>.exists_gt
  apply K.convex.openSegment_interior_self_subset_interior hx (show A _ ∈ K from hr')
  rw [← image_openSegment]
  refine ⟨y, ?_, rfl⟩
  nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) x y, ← image_openSegment]
  exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, hr⟩, h⟩

private theorem section_regular (K : ConvexBody V) (hi : (interior (K : Set V)).Nonempty)
    (u : V) (hu : ‖u‖ = 1) (t : ℝ)
    (ht : t ∈ Ioo (-bodySupport K (-u)) (bodySupport K u)) :
    let f := fun s : ℝ => (volume {x : (ℝ ∙ u)ᗮ | s • u + (x : V) ∈ K}).toReal
    0 < f t ∧ ContinuousAt f t := by
  let U := (ℝ ∙ u)ᗮ
  let A : ℝ → U →ᵃ[ℝ] V := fun s => AffineMap.const ℝ U (s • u) + U.subtype.toAffineMap
  let S := fun s => A s ⁻¹' (K : Set V)
  have hc (s : ℝ) : Continuous (A s) :=
    continuous_const.add continuous_subtype_val
  have hm (s : ℝ) : MeasurableSet (S s) := (K.isCompact.isClosed.preimage (hc s)).measurableSet
  let B := U.orthogonalProjectionOnto '' (K : Set V)
  have hb : IsCompact B := K.isCompact.image U.orthogonalProjectionOnto.continuous
  have hsub (s : ℝ) : S s ⊆ B := by
    intro x hx
    refine ⟨s • u + (x : V), hx, ?_⟩
    have hs : s • u ∈ Uᗮ := by
      simp only [U, Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
    rw [map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hs, zero_add]
    simp
  obtain ⟨z, hz⟩ := interior_height K hi u hu t ht
  change A t z ∈ interior (K : Set V) at hz
  constructor
  · apply ENNReal.toReal_pos _ (measure_mono (hsub t) |>.trans_lt hb.measure_lt_top).ne
    have hp := (isOpen_interior.preimage (hc t)).measure_pos volume ⟨z,hz⟩
    exact (hp.trans_le (measure_mono (preimage_mono interior_subset))).ne'
  let F := fun s => (S s).indicator (1 : U → ℝ)
  have he (s : ℝ) : volume.real (S s) = ∫ x, F s x := (integral_indicator_one (hm s)).symm
  change ContinuousAt (fun s => volume.real (S s)) t
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := F t)
    (B.indicator (1 : U → ℝ)) (Eventually.of_forall fun s =>
      (measurable_const.indicator (hm s)).aestronglyMeasurable) ?_ ?_ ?_
  · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S s
    · simp [F, hx, hsub s hx]
    · simp [F, hx, indicator_nonneg]
  · exact (integrable_indicator_iff hb.measurableSet).mpr (integrableOn_const hb.measure_lt_top.ne)
  · have hn : ∀ᵐ x ∂volume, x ∉ frontier (S t) := by
      simpa [ae_iff] using (K.convex.affine_preimage (A t)).addHaar_frontier volume
    filter_upwards [hn] with x hx
    have hcont : Continuous (fun s => A s x) :=
      (continuous_id.smul continuous_const).add continuous_const
    apply tendsto_const_nhds.congr'
    by_cases hxt : x ∈ S t
    · have hy : x ∈ interior (S t) := by
        by_contra h
        exact hx ⟨subset_closure hxt, h⟩
      have ha := lift_interior K (A t) hz hy
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp ha)]
        with s hs
      exact (indicator_of_mem hxt _).trans (indicator_of_mem (show x ∈ S s from hs) _).symm
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (K.isCompact.isClosed.isOpen_compl.mem_nhds (show A t x ∉ K from hxt))] with s hs
      exact (indicator_of_notMem hxt _).trans (indicator_of_notMem (show x ∉ S s from hs) _).symm

private theorem section_integral (K : ConvexBody V) (u : V) (hu : ‖u‖ = 1)
    (g : ℝ → ℝ) (hg : Continuous g) :
    let f := fun t : ℝ => (volume {x : (ℝ ∙ u)ᗮ | t • u + (x : V) ∈ K}).toReal
    Integrable (fun t => g t * f t) ∧
    (∫ t, g t * f t) = ∫ x in (K : Set V), g ⟪u,x⟫ := by
  let L := ℝ ∙ u
  let e : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton u hu
  let H := (K : Set V).indicator (fun x => g ⟪u,x⟫)
  have hi : Integrable H := (integrable_indicator_iff K.isCompact.measurableSet).mpr
    ((hg.comp (continuous_const.inner continuous_id)).continuousOn.integrableOn_compact K.isCompact)
  obtain ⟨_, hint, heq⟩ := OrthogonalVolumeSplit.fubini L Lᗮ rfl 0 H hi
  let G := fun y : L => ∫ x : Lᗮ, H (0 + ((y : V) + (x : V)))
  have he : (G ∘ e) = fun t : ℝ =>
      g t * (volume {x : Lᗮ | t • u + (x : V) ∈ K}).toReal := by
    funext t
    let S := {x : Lᗮ | t • u + (x : V) ∈ K}
    have hm : MeasurableSet S :=
      (K.isCompact.isClosed.preimage (continuous_const.add continuous_subtype_val)).measurableSet
    have hh : (fun x : Lᗮ => H (0 + ((e t : V) + (x : V)))) = S.indicator (fun _ => g t) := by
      funext x
      change H (0 + (t • u + (x : V))) = _
      rw [zero_add]
      have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
      by_cases hx : t • u + (x : V) ∈ K
      · rw [indicator_of_mem (show x ∈ S from hx)]
        unfold H
        rw [indicator_of_mem hx, inner_add_right, ho, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu]
        simp
      · exact (indicator_of_notMem hx _).trans (indicator_of_notMem (show x ∉ S from hx) _).symm
    change (∫ x : Lᗮ, H (0 + ((e t : V) + (x : V)))) = _
    rw [hh, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  have h1 : Integrable (G ∘ e) := e.measurePreserving.integrable_comp_of_integrable hint
  have h2 : (∫ t, (G ∘ e) t) = ∫ x, H x :=
    (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding G).trans heq.symm
  rw [he] at h1 h2
  exact ⟨h1, h2.trans (integral_indicator K.isCompact.measurableSet)⟩

theorem section_profile : GSectionProfileSpec.section_profile := by
  intro V _ _ _ _ _ K hi u hu f I
  have h0 : Integrable f ∧ (∫ t, f t) = (volume (K : Set V)).toReal := by
    simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real, f] using
      section_integral K u hu (fun _ => 1) continuous_const
  have h1 := section_integral K u hu (fun t => t) continuous_id
  have hp := (volume_pos_iff_interior_nonempty _ K.isCompact K.convex).mpr hi
  refine ⟨fun t ht => (section_regular K hi u hu t ht).1,
    fun t ht => (section_regular K hi u hu t ht).2.continuousWithinAt,
    h0.1, h1.1, h0.2, hp, ?_⟩
  have hid : IntegrableOn (fun x : V => x) (K : Set V) :=
    continuous_id.continuousOn.integrableOn_compact K.isCompact
  have he : (∫ t, t * f t) = ⟪u, ∫ x in (K : Set V), x⟫ :=
    h1.2.trans ((innerSL ℝ u).integral_comp_comm hid)
  rw [he, volumeCentroid, real_inner_smul_left, real_inner_comm]

end A056.Geometry
