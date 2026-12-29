import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GrassmannPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneCompact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialGram
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace A056.GrassmannPush
variable {N m : ℕ} {U W : Set (E N)}

private theorem ext_plane {S T : G N m} (h : planeSubspace S = planeSubspace T) : S = T := by
  apply Subtype.ext
  rw [plane_projection S, plane_projection T, h]

theorem image_space : GrassmannPushSpec.image_space := by
  intro N m A S hA
  have h : Module.finrank ℝ ((planeSubspace S).map A.toLinearMap) = m :=
    (Submodule.equivMapOfInjective A.toLinearMap hA _).finrank_eq.symm.trans S.property.2
  simp only [planeImage, dite_eq_left h]
  exact Submodule.range_starProjection _

-- Restrict the codomain to S before applying the equal-dimension normDet formula.
private theorem factor {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] (f : D →L[ℝ] E N) (A : E N →L[ℝ] E N)
    (S : G N m) (hd : Module.finrank ℝ D = m) (hf : ∀ x, f x ∈ planeSubspace S) :
    columnJacobian (A.comp f) = planeJacobian A S * columnJacobian f := by
  unfold planeJacobian
  rw [GramVolumes.column_eq, GramVolumes.column_eq, GramVolumes.column_eq]
  have e := LinearMap.normDet_comp_of_finrank_eq
    (f.toLinearMap.codRestrict (planeSubspace S) hf)
    (A.toLinearMap.domRestrict (planeSubspace S)) (hd.trans S.property.2.symm)
  rw [LinearMap.normDet_codRestrict] at e
  exact e

theorem chain : GrassmannPushSpec.chain := by
  intro N m A B S ha hb
  constructor
  · apply ext_plane
    rw [image_space (B.comp A) S (hb.comp ha), image_space _ _ hb, image_space _ _ ha, ← Submodule.map_comp]
    rfl
  · refine factor (A.comp (planeSubspace S).subtypeL) B (planeImage A S) S.property.2 ?_
    intro x
    rw [image_space _ _ ha]
    exact ⟨x, x.property, rfl⟩

private abbrev Pairs (N m : ℕ) :=
  {A : E N →L[ℝ] E N // Function.Injective A} × G N m

private theorem image_cont :
    Continuous (fun p : Pairs N m => planeImage p.1.val p.2) := by
  have := plane_compact N m
  apply continuous_of_isClosed_graph
  -- The image lies in T exactly when its projection onto T fixes every vector.
  let L := fun p : Pairs N m × G N m => p.1.1.val.comp p.1.2.val
  have hl : Continuous L := (continuous_subtype_val.comp continuous_fst.fst).clm_comp
    (continuous_subtype_val.comp continuous_fst.snd)
  convert isClosed_eq ((continuous_subtype_val.comp continuous_snd).clm_comp hl) hl using 1
  ext ⟨⟨⟨A, ha⟩, S⟩, T⟩
  change planeImage A S = T ↔ T.val.comp (A.comp S.val) = A.comp S.val
  rw [plane_projection T, ContinuousLinearMap.ext_iff]
  simp only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff]
  constructor
  · rintro rfl x
    rw [image_space _ _ ha]
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · intro h
    apply ext_plane
    apply Submodule.eq_of_le_of_finrank_eq _ ((planeImage A S).property.2.trans T.property.2.symm)
    change planeSubspace (planeImage A S) ≤ planeSubspace T
    rw [image_space _ _ ha]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact h x

private theorem col_cont {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] : Continuous (columnJacobian (V := D) (W := E N)) := by
  unfold columnJacobian
  simp only [ContinuousLinearMap.adjoint_toLinearMap]
  exact (ContinuousLinearMap.continuous_det.comp
    (ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id)).sqrt

theorem joint : GrassmannPushSpec.joint := by
  intro N m
  refine image_cont.prodMk ?_
  rw [continuous_iff_continuousAt]
  intro p
  -- Near p the projection from the fixed plane has nonzero Jacobian.
  let D := planeSubspace p.2
  let f := fun q : Pairs N m => q.2.val.comp D.subtypeL
  have hf : Continuous f := (continuous_subtype_val.comp continuous_snd).clm_comp continuous_const
  have h1 : columnJacobian (f p) = 1 := by
    have e : f p = D.subtypeL := by
      apply ContinuousLinearMap.ext; intro x
      change p.2.val x = (x : E N)
      rw [plane_projection]
      exact Submodule.starProjection_eq_self_iff.mpr x.property
    rw [e, GramVolumes.column_eq]
    exact LinearMap.normDet_subtype D
  have hn := (col_cont.comp hf).continuousAt (x := p) |>.eventually_ne (by rw [h1]; norm_num : columnJacobian (f p) ≠ 0)
  apply ((col_cont.comp ((continuous_subtype_val.comp continuous_fst).clm_comp hf)).continuousAt.div
    (col_cont.comp hf).continuousAt (by change columnJacobian (f p) ≠ 0; rw [h1]; norm_num)).congr
  filter_upwards [hn] with q hq
  exact (div_eq_iff hq).mpr (factor (f q) q.1.val q.2 p.2.property.2 fun x => ⟨_, rfl⟩)

private theorem deriv_inj (F : C1Diffeomorphism U W) {x : E N} (hx : x ∈ U) :
    Function.Injective (fderiv ℝ F.val.1 x) := by
  obtain ⟨⟨f,g⟩,hu,hw,hf,hg,hi,df,dg⟩ := F
  have he : g ∘ f =ᶠ[𝓝 x] id := Filter.mem_of_superset (hu.mem_nhds hx) fun _ h => hi.1 h
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((dg.differentiableOn one_ne_zero).differentiableAt (hw.mem_nhds (hf hx)))
    ((df.differentiableOn one_ne_zero).differentiableAt (hu.mem_nhds hx)), fderiv_id] at e
  exact Function.LeftInverse.injective (g := fderiv ℝ g (f x))
    (fun y => DFunLike.congr_fun e y)

theorem bundle_continuous : GrassmannPushSpec.bundle_continuous := by
  intro N m U W F
  have df := F.property.2.2.2.2.2.1
  have h := (df.continuousOn_fderiv_of_isOpen F.property.1 le_rfl).domRestrict
  have c := (joint N m).comp
    (((h.subtype_mk fun x => deriv_inj F x.property).comp
      (continuous_fst (Y := G N m))).prodMk continuous_snd)
  exact ⟨((df.continuousOn.domRestrict.comp continuous_fst).subtype_mk
    fun z => F.property.2.2.1 z.1.property).prodMk c.fst, c.snd⟩

theorem weight_radon : GrassmannPushSpec.weight_radon := by
  intro N m U V
  have := V.property.1.locallyCompactSpace
  have := plane_compact N m
  have := V.property.2.2.2.1
  have : IsFiniteMeasureOnCompacts V.weight := by
    constructor
    intro K hK
    rw [Varifold.weight, Measure.map_apply measurable_fst hK.measurableSet]
    exact lt_of_le_of_lt (measure_mono (show Prod.fst ⁻¹' K ⊆ K ×ˢ (univ : Set (G N m))
      from fun x hx => ⟨hx, trivial⟩)) (hK.prod isCompact_univ).measure_lt_top
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem push_test : GrassmannPushSpec.push_test := by
  intro N m U W V F φ hφ
  obtain ⟨hc, hj⟩ := bundle_continuous (m := m) F
  rw [Varifold.push, lintegral_map hφ hc.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun x => φ (bundleMap F x))
      hj.measurable.ennreal_ofReal (hφ.comp hc.measurable)]
  apply lintegral_congr
  intro z
  exact mul_comm _ _

theorem push_radon : GrassmannPushSpec.push_radon := by
  intro N m U W V F
  have := F.property.2.1.locallyCompactSpace
  have := plane_compact N m
  have := V.property.2.2.2.1
  obtain ⟨hc, hj⟩ := bundle_continuous (m := m) F
  let g : W → U := fun x => ⟨F.val.2 x, F.property.2.2.2.1 x.property⟩
  have hg : Continuous g :=
    F.property.2.2.2.2.2.2.continuousOn.domRestrict.subtype_mk _
  have : IsFiniteMeasureOnCompacts (V.push F) := by
    constructor
    intro K hK
    -- Bound all preimages using the inverse on the base and the full compact fiber.
    have ht := (hK.image (hg.comp continuous_fst)).prod (isCompact_univ (X := G N m))
    have hs : bundleMap F ⁻¹' K ⊆ ((g ∘ Prod.fst) '' K) ×ˢ (univ : Set (G N m)) :=
      fun z hz => ⟨⟨bundleMap F z, hz, Subtype.ext (F.property.2.2.2.2.1.1 z.1.property)⟩, trivial⟩
    obtain ⟨b,hb⟩ := ht.bddAbove_image hj.continuousOn
    rw [Varifold.push, Measure.map_apply hc.measurable hK.measurableSet,
      withDensity_apply _ (hc.measurable hK.measurableSet)]
    refine setLIntegral_lt_top_of_le_nnreal
      ((measure_mono hs).trans_lt ht.measure_lt_top).ne ⟨b.toNNReal, fun z hz => ?_⟩
    exact ENNReal.ofReal_le_ofReal (hb (mem_image_of_mem _ (hs hz)))
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem push_id : GrassmannPushSpec.push_id := by
  intro N m U V I hi
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [push_test V I φ hφ]
  apply lintegral_congr
  intro z
  have he : I.val.1 =ᶠ[𝓝 (z.1 : E N)] id :=
    Filter.mem_of_superset (I.property.1.mem_nhds z.1.property) fun _ hx => hi hx
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id] at hd
  have hb : bundleMap I z = z := by
    refine Prod.ext (Subtype.ext (hi z.1.property)) ?_
    simp only [bundleMap, hd]
    apply ext_plane
    rw [image_space _ _ (fun _ _ h => h)]
    exact Submodule.map_id _
  rw [hb, hd]
  have hj : planeJacobian (ContinuousLinearMap.id ℝ (E N)) z.2 = 1 := by
    rw [planeJacobian, GramVolumes.column_eq]
    exact LinearMap.normDet_subtype _
  rw [hj, ENNReal.ofReal_one, mul_one]

theorem push_comp : GrassmannPushSpec.push_comp := by
  intro N m U W Z V F H
  let P : Varifold W m := ⟨V.push F, F.property.2.1, V.property.2.1, push_radon V F⟩
  obtain ⟨hu,hw,hf,hg,hi,df,dg⟩ := F.property
  obtain ⟨_,hz,ha,hb,hj,da,db⟩ := H.property
  let K : C1Diffeomorphism U Z :=
    ⟨(H.val.1 ∘ F.val.1, F.val.2 ∘ H.val.2), hu, hz, ha.comp hf, hg.comp hb,
      hi.comp hj hf hb, da.comp df hf, dg.comp db hb⟩
  refine ⟨P, K, rfl, rfl, ?_⟩
  apply Measure.ext_of_lintegral
  intro φ hφ
  obtain ⟨hc,hJ⟩ := bundle_continuous (m := m) H
  rw [push_test P H φ hφ, push_test V K φ hφ, show P.val = V.push F from rfl,
    push_test V F (fun z => φ (bundleMap H z) * ENNReal.ofReal (planeJacobian (fderiv ℝ H.val.1 z.1) z.2))
      ((hφ.comp hc.measurable).mul hJ.measurable.ennreal_ofReal)]
  apply lintegral_congr
  intro z
  have hd : fderiv ℝ K.val.1 z.1 =
      (fderiv ℝ H.val.1 (F.val.1 z.1)).comp (fderiv ℝ F.val.1 z.1) :=
    fderiv_comp (z.1 : E N)
      ((da.differentiableOn one_ne_zero).differentiableAt (hw.mem_nhds (hf z.1.property)))
      ((df.differentiableOn one_ne_zero).differentiableAt (hu.mem_nhds z.1.property))
  obtain ⟨hp,hm⟩ := chain _ _ z.2 (deriv_inj F z.1.property) (deriv_inj H (hf z.1.property))
  have he : bundleMap K z = bundleMap H (bundleMap F z) := by
    refine Prod.ext rfl ?_
    simp only [bundleMap, hd]
    exact hp
  rw [he, hd, hm, ENNReal.ofReal_mul
    (show 0 ≤ planeJacobian (fderiv ℝ H.val.1 (F.val.1 z.1)) (planeImage (fderiv ℝ F.val.1 z.1) z.2)
      from Real.sqrt_nonneg _), mul_assoc]
  rfl

end A056.GrassmannPush
