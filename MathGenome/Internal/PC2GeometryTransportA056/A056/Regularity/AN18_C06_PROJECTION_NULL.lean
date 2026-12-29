import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_PROJECTION_NULL
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.ProjectionComponent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_BESICOVITCH_FEDERER
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_HAUSDORFF
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HaarGeometry

noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal InnerProductSpace
namespace A056.ProjectionNull
variable {N m : ℕ}

abbrev Index (N m : ℕ) := {s : Finset (Fin N) // s.card = m}

def coordPlane (s : Index N m) : G N m := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let U := Submodule.span ℝ (range fun j : s.val => b j)
  refine ⟨U.starProjection, isStarProjection_starProjection, ?_⟩
  rw [Submodule.range_starProjection]
  have hi := b.orthonormal.linearIndependent.comp (fun j : s.val => j.val)
    Subtype.val_injective
  exact (finrank_span_eq_card hi).trans ((Fintype.card_coe _).trans s.property)

lemma coord_apply (s : Index N m) (j : Fin N) :
    (coordPlane s).val (EuclideanSpace.basisFun (Fin N) ℝ j) =
      if j ∈ s.val then EuclideanSpace.basisFun (Fin N) ℝ j else 0 := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let U := Submodule.span ℝ (range fun i : s.val => b i)
  change U.starProjection (b j) = _
  split
  next h =>
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.subset_span (mem_range.mpr ⟨⟨j,h⟩,rfl⟩))
  next h =>
    rw [U.starProjection_apply_eq_zero_iff]
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact b.orthonormal.inner_eq_zero (fun e => h (e.symm ▸ i.property))
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
    | smul r x _ hx => simp [inner_smul_right, hx]

lemma expansion (g : O N) (a : Covector N m) :
    (∑ s : Index N m, exteriorPullback (rotatePlane (coordPlane s) g).val m a) = a := by
  classical
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).map g
  have act (s : Index N m) (j : Fin N) :
      (rotatePlane (coordPlane s) g).val (b j) = if j ∈ s.val then b j else 0 := by
    change ((planeSubspace (coordPlane s)).map g.toLinearEquiv.toLinearMap).starProjection
      (b j) = _
    rw [Submodule.starProjection_map_apply, ← plane_projection]
    simp only [b, OrthonormalBasis.map_apply, LinearIsometryEquiv.symm_apply_apply, coord_apply, apply_ite g, map_zero]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.toBasis.ext_alternating
  intro v hv
  let t : Index N m := ⟨Finset.univ.image v, by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ]
    exact Fintype.card_fin m⟩
  change (∑ s : Index N m, exteriorPullback (rotatePlane (coordPlane s) g).val m a)
    (fun i => b (v i)) = a (fun i => b (v i))
  rw [ContinuousAlternatingMap.sum_apply, Finset.sum_eq_single t]
  · change a (fun i => (rotatePlane (coordPlane t) g).val (b (v i))) = _
    congr 1
    funext i
    rw [act, ite_eq_left (show v i ∈ t.val from Finset.mem_image_of_mem v (Finset.mem_univ i))]
  · intro s _ h
    obtain ⟨i,hi⟩ : ∃ i, v i ∉ s.val := by
      by_contra! hall
      apply h
      symm
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le _ (by rw [s.property,t.property])
      exact Finset.image_subset_iff.mpr fun i _ => hall i
    change a (fun i => (rotatePlane (coordPlane s) g).val (b (v i))) = _
    exact a.map_coord_zero i ((act s _).trans (ite_eq_right hi))
  · simp

lemma image_null {k : ℕ} {A : Set (E N)} (h : H m A = 0) (p : E N →L[ℝ] E k) :
    H m (p '' A) = 0 :=
  nonpos_iff_eq_zero.mp ((H_image_le_lipschitz (A := A) p.lipschitzWith.lipschitzOnWith
    (Nat.cast_nonneg m)).trans_eq (by rw [h, mul_zero]))

lemma factor_null {A : Set (E N)} (V : G N m) (h : H m (V.val '' A) = 0)
    (a : Covector N m) :
    ∃ (p : E N →L[ℝ] E m) (c : Covector m m),
      volume (p '' A) = 0 ∧ exteriorPullback p m c = exteriorPullback V.val m a := by
  let U := planeSubspace V
  have hd : Module.finrank ℝ U = m := V.property.2
  let e : U ≃ₗᵢ[ℝ] E m := ((stdOrthonormalBasis ℝ U).reindex (finCongr hd)).repr
  let p := e.toContinuousLinearEquiv.toContinuousLinearMap.comp U.orthogonalProjectionOnto
  let i := U.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hp (x : E N) : i (p x) = V.val x := by
    change (e.symm (e (U.orthogonalProjectionOnto x)) : U).val = _
    rw [LinearIsometryEquiv.symm_apply_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      ← plane_projection]
  refine ⟨p, exteriorPullback i m a, ?_, ?_⟩
  · rw [← show H (X := E m) m = volume from H_eq_euclideanVolume m]
    apply measure_mono_null _ (image_null h p)
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨V.val x, mem_image_of_mem _ hx, ?_⟩
    rw [plane_projection V]
    change p (U.starProjection x) = p x
    simp [p]
    rw [U.starProjection_apply, U.orthogonalProjectionOnto_mem_subspace_eq_self]
  · apply ContinuousAlternatingMap.ext
    intro v
    change a (fun j => i (p (v j))) = a (fun j => V.val (v j))
    simp only [hp]

lemma null_of_rotation (hm : 1 ≤ m) {T : AmbientCurrent N m} (ht : CompactNormal T)
    (hl : HasLocallyFiniteMass T) (A : Set (E N)) (g : O N)
    (hg : ∀ s : Index N m, H m ((rotatePlane (coordPlane s) g).val '' A) = 0) :
    currentMeasure T hl (Subtype.val ⁻¹' A) = 0 := by
  classical
  obtain ⟨hex,he,_⟩ := CurrentMeasure.representation T hl
  obtain ⟨ν,hν⟩ := hex.exists
  rw [he ν hν]
  obtain ⟨τ,hτ,hu,_,hr⟩ := hν.2
  let S := (Subtype.val : ↥(⊤ : Opens (E N)) → E N) ⁻¹' A
  have ha (a : Covector N m) : ∀ᵐ x ∂ν.variation.restrict S, τ x a = 0 := by
    have hs (s : Index N m) : ∀ᵐ x ∂ν.variation.restrict S,
        τ x (exteriorPullback (rotatePlane (coordPlane s) g).val m a) = 0 := by
      obtain ⟨p,c,hp,hc⟩ := factor_null _ (hg s) a
      rw [← hc]
      have hz := (ProjectionComponent.null hm T ht ν hν τ hτ hu hr p c
        (toMeasurable volume (p '' A)) (measurableSet_toMeasurable _ _)
        (by rw [measure_toMeasurable, hp])).1
      exact ae_restrict_of_ae_restrict_of_subset
        (fun x hx => subset_toMeasurable volume (p '' A) (mem_image_of_mem p hx)) hz
    filter_upwards [ae_all_iff.mpr hs] with x hx
    rw [← expansion g a, map_sum]
    exact Finset.sum_eq_zero fun s _ => hx s
  let b := Module.finBasis ℝ (Covector N m)
  have bad : ∀ᵐ _x ∂ν.variation.restrict S, False := by
    filter_upwards [ae_all_iff.mpr (fun i => ha (b i)), ae_restrict_of_ae hu] with x hx h
    have hzero : τ x = 0 := by
      apply ContinuousLinearMap.coe_injective
      exact b.ext hx
    rw [hzero, massNorm_eq_norm] at h
    exact zero_ne_one ((norm_zero (E := ExteriorVector N m)).symm.trans h)
  exact ae_restrict_eq_bot.mp (Filter.empty_mem_iff_bot.mp bad)

lemma good_rotation (hm : 1 ≤ m) (hn : m < N) {A : Set (E N)}
    (ha : MeasurableSet A) (hp : PurelyUnrectifiable m A) (hf : H m A < ∞) :
    ∃ g : O N, ∀ s : Index N m, H m ((rotatePlane (coordPlane s) g).val '' A) = 0 := by
  have hc : MeasurableSet[(H (X := E N) m).toOuterMeasure.caratheodory] A :=
    (OuterMeasure.isCaratheodory_iff _).mpr fun B => (measure_inter_add_sdiff B ha).symm
  have h : ∀ᵐ g ∂orthogonalHaar (E N), ∀ s : Index N m,
      H m ((rotatePlane (coordPlane s) g).val '' A) = 0 := by
    refine ae_all_iff.mpr fun s => ?_
    exact ae_of_ae_map (continuous_rotatePlane (coordPlane s)).measurable.aemeasurable
      ((BesicovitchFederer.pure_iff hm hn hc hf (coordPlane s)).mp hp)
  exact h.exists

theorem mass_null : ProjectionNullSpec.mass_null := by
  intro N m hm T ht
  have hl := ProjectionComponent.localMass ht.2.1
  have hz (A : Set (E N)) (h : H m A = 0) :
      currentMeasure T hl (Subtype.val ⁻¹' A) = 0 :=
    null_of_rotation hm ht hl A 1 fun _ => image_null h _
  refine ⟨hl,hz,?_⟩
  intro A ha hp hsf
  rcases lt_trichotomy m N with hn | rfl | hn
  · let μ := (H (X := E N) m).restrict A
    have cover : A = ⋃ i, spanningSets μ i ∩ A := by
      rw [← iUnion_inter, iUnion_spanningSets, univ_inter]
    rw [cover, preimage_iUnion]
    apply measure_iUnion_null
    intro i
    have hf := measure_spanningSets_lt_top μ i
    unfold μ at hf
    rw [Measure.restrict_apply (measurableSet_spanningSets _ _)] at hf
    have hpi : PurelyUnrectifiable m (spanningSets μ i ∩ A) := fun B hb =>
      measure_mono_null (inter_subset_inter inter_subset_right (Subset.refl B)) (hp B hb)
    obtain ⟨g,hg⟩ := good_rotation hm hn ((measurableSet_spanningSets μ i).inter ha) hpi hf
    exact null_of_rotation hm ht hl _ g hg
  · have hr : CountablyRectifiable m (univ : Set (E m)) := by
      refine ⟨fun _ => univ, fun _ => id, fun _ => ⟨1, LipschitzWith.id.lipschitzOnWith⟩, ?_⟩
      apply measure_mono_null _ (measure_empty (μ := H (X := E m) m))
      exact fun x hx => (hx.2 (mem_iUnion.mpr ⟨0,x,mem_univ _,rfl⟩)).elim
    apply hz
    simpa using hp univ hr
  · apply null_of_rotation hm ht hl A 1
    intro s
    exact False.elim (hn.not_ge (by simpa [s.property] using s.val.card_le_univ))

end A056.ProjectionNull
