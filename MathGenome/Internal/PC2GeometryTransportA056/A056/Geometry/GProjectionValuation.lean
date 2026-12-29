import Mathlib.Topology.MetricSpace.Closeds
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GProjectionValuation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMotionLaws
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GValuationData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_03

noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped Pointwise
namespace A056.Geometry
variable {n k : ℕ}
namespace GProjectionValuation

abbrev projectedVolume (K : Set (E n)) (W : G n k) := Geometry.projectedVolume K W
abbrev meanProjectedVolume (V : G n k) (K : Set (E n)) := Geometry.meanProjectedVolume V K

end GProjectionValuation

private def asCompact {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : ConvexBody H) : NonemptyCompacts H := ⟨⟨K, K.isCompact⟩, K.nonempty⟩

private theorem asCompact_iso {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Isometry (asCompact (H := H)) := by
  intro K L
  exact ConvexBody.hausdorffEDist_coe K L

private theorem rotVol (K : Set (E n)) (V : G n k) (g : O n) :
    projectedVolume K (rotatePlane V g) = projectedVolume (g.symm '' K) V := by
  let U := rotatePlane V g
  let e : ↥(planeSubspace V) ≃ₗᵢ[ℝ] ↥(planeSubspace U) :=
    (g.submoduleMap (planeSubspace V)).trans
      (LinearIsometryEquiv.ofEq _ _ (rotatePlane_subspace V g).symm)
  have he (x : E n) : (planeSubspace U).orthogonalProjectionOnto x =
      e ((planeSubspace V).orthogonalProjectionOnto (g.symm x)) := by
    apply Subtype.ext
    change (planeSubspace U).starProjection x = g ((planeSubspace V).starProjection (g.symm x))
    unfold U
    rw [rotatePlane_subspace, Submodule.starProjection_map_apply]
  have hi : (planeSubspace U).orthogonalProjectionOnto '' K =
      e '' ((planeSubspace V).orthogonalProjectionOnto '' (g.symm '' K)) := by
    rw [image_image, image_image]
    exact congrArg (· '' K) (funext he)
  simp only [projectedVolume, measureReal_def]
  rw [hi, ← e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding,
    e.injective.preimage_image]

private theorem rotCont (V : G n k) :
    Continuous (fun p : ConvexBody (E n) × SO n =>
      projectedVolume p.1 (rotatePlane V p.2.val)) := by
  let P := (planeSubspace V).orthogonalProjectionOnto
  let T (p : ConvexBody (E n) × SO n) := P.comp (p.2.val.symm : E n →L[ℝ] E n)
  let B (p : ConvexBody (E n) × SO n) : ConvexBody (planeSubspace V) :=
    ⟨T p '' (p.1 : Set (E n)), p.1.convex.linear_image (T p).toLinearMap,
      p.1.isCompact.image (T p).continuous, p.1.nonempty.image _⟩
  have ht : Continuous (Function.uncurry (fun p x => T p x)) := by
    exact P.continuous.comp (((continuous_orthogonal_operator (E n)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inv).clm_apply
        continuous_snd)
  have hb : Continuous B := by
    apply asCompact_iso.isEmbedding.continuous_iff.mpr
    exact (asCompact_iso.continuous.comp continuous_fst).nonemptyCompacts_map' ht
  have hv : Continuous (fun p => (volume (B p : Set (planeSubspace V))).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous (continuous_body_volume.comp hb)
      (fun p => (B p).isCompact.measure_ne_top)
  apply hv.congr
  intro p
  rw [rotVol]
  simp only [projectedVolume, measureReal_def]
  rw [image_image]
  rfl

private theorem orbitFixed (B : ConvexBody (E n)) (V : G n k) :
    Continuous (fun g : SO n => projectedVolume B (rotatePlane V g.val)) := by
  have hm : Continuous (fun g : SO n => (B,g)) := continuous_const.prodMk continuous_id
  have h := (rotCont V).comp hm
  simp only [Function.comp_def] at h
  exact h

private theorem planeQuotient (V : G n k) :
    Topology.IsQuotientMap (fun g : SO n => rotatePlane V g.val) := by
  have hf : Continuous (fun g : SO n => rotatePlane V g.val) :=
    (continuous_rotatePlane V).comp continuous_subtype_val
  exact hf.isClosedMap.isQuotientMap hf (fun W => (rotation_planes V W).1)

theorem projectedVolume_continuous (K : Set (E n)) (hc : IsCompact K) (hv : Convex ℝ K) :
    Continuous (projectedVolume K : G n k → ℝ) := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · have he : (projectedVolume ∅ : G n k → ℝ) = fun _ => 0 := by
      funext W
      simp [projectedVolume]
    rw [he]
    exact continuous_const
  rw [continuous_iff_continuousAt]
  intro V
  let B : ConvexBody (E n) := ⟨K,hv,hc,hne⟩
  have hq := (planeQuotient V).continuous_iff (g := (projectedVolume (B : Set (E n)) : G n k → ℝ))
  simp only [Function.comp_def] at hq
  have h := hq.mpr (orbitFixed B V)
  exact h.continuousAt

private theorem projInter (V : G n k) (K L : Set (E n)) (hc : IsCompact K)
    (hd : IsCompact L) (hu : Convex ℝ (K ∪ L)) :
    (planeSubspace V).orthogonalProjectionOnto '' (K ∩ L) =
      (planeSubspace V).orthogonalProjectionOnto '' K ∩
      (planeSubspace V).orthogonalProjectionOnto '' L := by
  let P := (planeSubspace V).orthogonalProjectionOnto
  refine Subset.antisymm (image_inter_subset _ _ _) ?_
  rintro y ⟨⟨a,ha,hya⟩,⟨b,hb,hyb⟩⟩
  have hf : Convex ℝ ((K ∪ L) ∩ P ⁻¹' {y}) :=
    hu.inter ((convex_singleton y).linear_preimage P.toLinearMap)
  obtain ⟨x,hx,hxl⟩ := isPreconnected_closed_iff.mp hf.isPreconnected K L
    hc.isClosed hd.isClosed inter_subset_left
    ⟨a,⟨Or.inl ha,hya⟩,ha⟩ ⟨b,⟨Or.inr hb,hyb⟩,hb⟩
  exact ⟨x,hxl,hx.2⟩

private theorem projInt (V : G n k) (K : Set (E n)) (hc : IsCompact K) (hv : Convex ℝ K) :
    Integrable (projectedVolume K) (ν V) := by
  let := plane_compact n k
  exact (projectedVolume_continuous K hc hv).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private theorem meanVal (V : G n k) : IsConvexValuation (meanProjectedVolume V) := by
  constructor
  · simp [meanProjectedVolume, projectedVolume]
  intro K L hc hv hd hw hu
  unfold meanProjectedVolume
  rw [← integral_add (projInt V _ (hc.union hd) hu)
      (projInt V _ (hc.inter hd) (hv.inter hw)),
    ← integral_add (projInt V _ hc hv) (projInt V _ hd hw)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun W => ?_
  simp only [projectedVolume]
  rw [image_union, projInter W K L hc hd hu]
  have h := (planeSubspace W).orthogonalProjectionOnto.continuous
  exact measureReal_union_add_inter (hd.image h).measurableSet
    (hc.image h).measure_ne_top (hd.image h).measure_ne_top

private theorem meanTrans (V : G n k) : IsTranslationInvariant (meanProjectedVolume V) := by
  intro K _ _ a
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun W => ?_
  let P := (planeSubspace W).orthogonalProjectionOnto
  have he : P '' ((fun x => a + x) '' K) = (fun x => P a + x) '' (P '' K) := by
    rw [image_image, image_image]
    simp only [map_add]
  simp only [projectedVolume, measureReal_def]
  rw [he, image_add_left, measure_preimage_add]

theorem meanProjectedVolume_smul (V : G n k) (K : Set (E n)) (_hc : IsCompact K)
    (_hv : Convex ℝ K) (t : ℝ) (ht : 0 ≤ t) :
    meanProjectedVolume V (t • K) = t ^ k * meanProjectedVolume V K := by
  unfold meanProjectedVolume
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun W => ?_
  let P := (planeSubspace W).orthogonalProjectionOnto
  have he : P '' (t • K) = t • (P '' K) := by
    change P '' ((t • ·) '' K) = (t • ·) '' (P '' K)
    rw [image_image, image_image]
    simp only [map_smul]
  have hd : Module.finrank ℝ (planeSubspace W) = k := W.property.2
  simp only [projectedVolume, measureReal_def]
  rw [he, Measure.addHaar_smul_of_nonneg volume ht, hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht _)]

theorem meanProjectedVolume_zero (V : G n 0) (K : Set (E n)) (hne : K.Nonempty) :
    meanProjectedVolume V K = 1 := by
  have h : (projectedVolume K : G n 0 → ℝ) = fun _ => 1 := by
    funext W
    have hd : Module.finrank ℝ (planeSubspace W) = 0 := W.property.2
    have : Subsingleton (planeSubspace W) := Module.finrank_zero_iff.mp hd
    have hu := (volume_coordinates (V := ↥(planeSubspace W))).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at hu
    have hz : euclideanVolume 0 univ = 1 := by
      have he : (unitBody (E 0) : Set (E 0)) = univ :=
        Subsingleton.eq_univ_of_nonempty (unitBody (E 0)).nonempty
      simpa only [κ, he] using κ_zero
    have hm : volume (univ : Set (planeSubspace W)) = 1 := by
      refine hu.trans ?_
      generalize Module.finrank ℝ (planeSubspace W) = d at hd ⊢
      subst d
      exact hz
    simp only [projectedVolume, measureReal_def,
      Subsingleton.eq_univ_of_nonempty (hne.image (planeSubspace W).orthogonalProjectionOnto),
      hm, ENNReal.toReal_one]
  simp [meanProjectedVolume, h]

private theorem meanOrbit (V : G n k) (K : Set (E n)) (hc : IsCompact K) (hv : Convex ℝ K) :
    meanProjectedVolume V K =
      ∫ g : SO n, projectedVolume K (rotatePlane V g.val) ∂rotationHaar n :=
  integral_planes V V _ (projInt V K hc hv).aestronglyMeasurable

private theorem meanRot (V : G n k) : IsProperRotationInvariant (meanProjectedVolume V) := by
  intro K hc hv g
  let L := g.val '' K
  have hl : IsCompact L := hc.image g.val.continuous
  have hw : Convex ℝ L := hv.linear_image g.val.toLinearMap
  let f (r : SO n) := projectedVolume L (rotatePlane V r.val)
  have hf : Continuous f := (projectedVolume_continuous L hl hw).comp
    ((continuous_rotatePlane V).comp continuous_subtype_val)
  have he : (∫ r, f r ∂rotationHaar n) = ∫ r, f (g * r) ∂rotationHaar n :=
    (congrArg (fun μ => ∫ r, f r ∂μ) ((rotation_laws n).2.2 g).1.symm).trans
      (integral_map (continuous_const.mul continuous_id).aemeasurable hf.aestronglyMeasurable)
  rw [meanOrbit V L hl hw, meanOrbit V K hc hv]
  refine he.trans (integral_congr_ae (Filter.Eventually.of_forall fun r => ?_))
  simp only [f, L]
  rw [rotVol, rotVol, image_image]
  have hi : (fun x => (g * r).val.symm (g.val x)) = r.val.symm := by
    funext x
    change r.val.symm (g.val.symm (g.val x)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hi]

private theorem meanCont (V : G n k) : IsHausdorffContinuous (meanProjectedVolume V) := by
  let f : C(ConvexBody (E n) × SO n, ℝ) :=
    ⟨fun p => projectedVolume p.1 (rotatePlane V p.2.val), rotCont V⟩
  let F := f.curry
  suffices Continuous (fun K => ∫ r, F K r ∂rotationHaar n) by
    exact this.congr (fun K => (meanOrbit V K K.isCompact K.convex).symm)
  rw [continuous_iff_continuousAt]
  intro K
  refine continuousAt_of_dominated (F := fun L r => F L r)
    (bound := fun _ => ‖F K‖ + 1) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun L => (F L).continuous.aestronglyMeasurable
  · filter_upwards [F.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖F K‖))] with L hL
    exact Filter.Eventually.of_forall fun r => ((F L).norm_coe_le_norm r).trans (le_of_lt hL)
  · exact Filter.Eventually.of_forall fun r =>
      (f.continuous.comp (continuous_id.prodMk (continuous_const (y := r)))).continuousAt

theorem meanProjectedVolume_valuation (V : G n k) :
    IsContinuousInvariantValuation (meanProjectedVolume V) :=
  ⟨meanVal V, meanCont V, meanTrans V, meanRot V⟩

end A056.Geometry
