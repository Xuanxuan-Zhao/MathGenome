import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.ConeProduct
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_SPINE
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace A056.Varifold
open ConeProductSpec
namespace SpineProof
variable {N m : ℕ} (C : Varifold (univ : Set (E N)) m) (L : Submodule ℝ (E N))

lemma factor_zero (W : Measure (Fiber L m)) (hw : Factor L C W)
    (ha : ∀ z ∈ C.val.support, z.1.val ∈ L) :
    ∀ p ∈ W.support, p.1 = 0 := by
  letI : IsLocallyFiniteMeasure W := hw.1.2.1
  have h : ∀ᵐ z ∂volume.prod W, assemble L z ∈ C.val.support := by
    refine ae_of_ae_map (f := assemble (m := m) L) (p := fun z => z ∈ C.val.support)
      (ProductProof.ca L).measurable.aemeasurable ?_
    rw [hw.2.2.1]
    exact Measure.support_mem_ae
  obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod (p := fun z => assemble L z ∈ C.val.support) h).exists
  intro p hp
  have hcl : IsClosed {q : Fiber L m | assemble L (u,q) ∈ C.val.support} :=
    C.val.isClosed_support.preimage ((ProductProof.ca L).comp (continuous_const.prodMk continuous_id))
  have hh : (u : E N) + (p.1 : E N) ∈ L :=
    ha _ (Measure.support_subset_of_isClosed hcl hu hp)
  have hx : (p.1 : E N) ∈ L := by simpa using L.sub_mem hh u.property
  exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal L _).mp p.1.property _ hx))

def graph (P : G N m) (x : E N) : GrassmannBundle (univ : Set (E N)) m :=
  (⟨x,trivial⟩,P)

lemma mg (P : G N m) : Measurable (graph P) :=
  measurable_id.subtype_mk.prodMk measurable_const

lemma unit_graph (P : G N m) :
    unitPlaneVarifold univ 0 P = ((H m).restrict (planeSubspace P : Set (E N))).map (graph P) := by
  unfold unitPlaneVarifold
  simp only [sub_zero]
  conv_rhs =>
    rw [← Measure.restrict_univ (μ := (H m).restrict (planeSubspace P : Set (E N))),
      ← map_comap_subtype_coe MeasurableSet.univ, Measure.map_map (mg P) measurable_subtype_coe]
  rfl

lemma plane_move (P : G N m) (k : ℝ≥0∞) (he : C.val = k • unitPlaneVarifold univ 0 P)
    (y : E N) (hy : y ∈ planeSubspace P) : C.TranslationInvariant y := by
  let e := IsometryEquiv.addRight y
  have hp : e ⁻¹' (planeSubspace P : Set (E N)) = planeSubspace P := by
    ext x
    change x + y ∈ planeSubspace P ↔ x ∈ planeSubspace P
    exact (planeSubspace P).add_mem_iff_left hy
  have hh : ((H m).restrict (planeSubspace P : Set (E N))).map e =
      (H m).restrict (planeSubspace P : Set (E N)) := by
    ext s hs
    rw [Measure.map_apply e.continuous.measurable hs,
      Measure.restrict_apply (e.continuous.measurable hs), Measure.restrict_apply hs,
      ← hp, ← preimage_inter, hp]
    simp only [H, Measure.smul_apply, e.hausdorffMeasure_preimage]
  change C.val.map (shift y) = C.val
  rw [he, unit_graph, Measure.map_smul _ (shift_meas y).aemeasurable,
    Measure.map_map (shift_meas y) (mg P)]
  exact congrArg (fun μ => k • μ) (by
    have h := congrArg (Measure.map (graph P)) hh
    rw [Measure.map_map (mg P) e.continuous.measurable] at h
    exact h)

open VarifoldTheory

lemma integer_plane (hn : C.val ≠ 0) (hi : C.IsIntegral) (P : G N m) (b : ℝ≥0∞)
    (he : C.val = b • unitPlaneVarifold univ 0 P) :
    ∃ k : ℕ, 0 < k ∧ C.val = (k : ℝ≥0∞) • unitPlaneVarifold univ 0 P := by
  classical
  obtain ⟨M,θ,T,hr,hi⟩ := hi
  obtain ⟨w,hw,hm,hpos,hwt,_⟩ := ambient_data hr
  let S : Set (E N) := planeSubspace P
  have hs : MeasurableSet S := (planeSubspace P).closed_of_finiteDimensional.measurableSet
  have ha : C.ambientWeight = b • (H m).restrict S := by
    rw [ambientWeight, weight, he, unit_graph, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_map measurable_subtype_coe measurable_fst,
      Measure.map_map (measurable_subtype_coe.comp measurable_fst) (mg P)]
    exact congrArg (fun μ => b • μ) Measure.map_id
  have hne : C.ambientWeight ≠ 0 := by
    unfold ambientWeight weight
    rwa [Ne, Measure.map_eq_zero_iff measurable_subtype_coe.aemeasurable,
      Measure.map_eq_zero_iff measurable_fst.aemeasurable]
  have hmem := (ambient_ac hr).ae_le (ae_restrict_mem₀ hr.1.2.1)
  have heq : ((H m).restrict M).withDensity (fun x => ENNReal.ofReal (w x)) =
      ((H m).restrict M).withDensity (S.indicator (fun _ => b)) := by
    rw [← hwt, withDensity_indicator hs, withDensity_const, Measure.restrict_restrict hs,
      inter_comm, ← Measure.restrict_restrict' hs, ← Measure.restrict_smul, ← ha,
      Measure.restrict_eq_self_of_ae_mem hmem]
  have hk : ∀ᵐ x ∂(H m).restrict M, ∃ k : ℕ, w x = (k : ℝ) := by
    rw [← surface_map hr, (MeasurableEmbedding.subtype_coe C.property.1.measurableSet).ae_map_iff]
    simpa only [hw] using hi
  letI : IsLocallyFiniteMeasure (surfaceWeight m M θ) := hr.1.2.2.2.2.2.2.2
  haveI : SigmaFinite C.ambientWeight := by
    rw [ambientWeight, hr.weight_eq]
    exact (MeasurableEmbedding.subtype_coe C.property.1.measurableSet).sigmaFinite_map
  haveI : SigmaFinite ((H m).restrict M) := by
    apply Measure.sigmaFinite_of_le C.ambientWeight
    rw [hwt]
    have h : (1 : E N → ℝ≥0∞) ≤ᵐ[(H m).restrict M] (fun x => ENNReal.ofReal (w x)) := by
      filter_upwards [hk,hpos] with x hx hp
      obtain ⟨k,hk⟩ := hx
      rw [hk] at hp ⊢
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (k : ℝ)
      rw [ENNReal.ofReal_natCast]
      have : 0 < k := by exact_mod_cast hp
      exact_mod_cast (show 1 ≤ k from this)
    simpa only [withDensity_one] using withDensity_mono h
  have he' := (withDensity_eq_iff_of_sigmaFinite hm.ennreal_ofReal
    (measurable_const.indicator hs).aemeasurable).mp heq
  haveI : NeZero C.ambientWeight := ⟨hne⟩
  obtain ⟨x,⟨k,hk⟩,hp,hx⟩ := (Filter.Eventually.filter_mono (ambient_ac hr).ae_le (hk.and (hpos.and he'))).exists
  dsimp only at hx
  rw [hk] at hp hx
  have hp' : 0 < k := by exact_mod_cast hp
  rw [ENNReal.ofReal_natCast] at hx
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h] at hx
    exact ⟨k,hp',by rw [he, hx]⟩
  · rw [Set.indicator_of_notMem h] at hx
    exact False.elim (hp'.ne' (by exact_mod_cast hx))

end SpineProof
open SpineProof

theorem spine_splitting : SpineSpec.statement := by
  intro N m C hm hn hs hi hc
  obtain ⟨ht,L,hl,hp,hd⟩ := translation_spine C hm hn hs hi hc
  obtain ⟨hj,W,hw⟩ := cone_product C hm hn hs hi hc L hl
  have ha (he : Module.finrank ℝ L = m) : ∀ z ∈ C.val.support, z.1.val ∈ L := by
    intro z hz
    have eq := Submodule.eq_of_le_of_finrank_eq (hp z hz) (he.trans z.2.property.2.symm)
    rw [eq]
    simpa using radial_support C 0 hm hs (constant C hm hs hc 0 rfl) z hz
  refine ⟨ht,L,hl,hd,fun p h => ⟨hp p h,hj p h⟩,⟨W,hw,fun e => factor_zero C L W hw (ha e)⟩,?_⟩
  constructor
  · intro he
    obtain ⟨z,hz⟩ := Measure.nonempty_support hn
    have hsub : C.M ⊆ {x | x.val - 0 ∈ planeSubspace z.2} := by
      have hcl : IsClosed {x : (univ : Set (E N)) | x.val - 0 ∈ planeSubspace z.2} :=
        (planeSubspace z.2).closed_of_finiteDimensional.preimage
          (continuous_subtype_val.sub continuous_const)
      apply Measure.support_subset_of_isClosed hcl
      change ∀ᵐ x ∂C.val.map Prod.fst, x.val - 0 ∈ planeSubspace z.2
      rw [ae_map_iff measurable_fst.aemeasurable hcl.measurableSet]
      filter_upwards [C.val.support_mem_ae] with q hq
      simpa using hp z hz (ha he q hq)
    obtain ⟨b,_,hb⟩ := constancy_plane C 0 z.2 hm hs hsub
    exact ⟨z.2,integer_plane C hn hi z.2 _ hb⟩
  · rintro ⟨P,k,_,he⟩
    have hle : planeSubspace P ≤ L := by
      intro y hy
      change y ∈ (L : Set (E N))
      rw [hl]
      exact ⟨⟨_,(ht 0).1⟩,⟨_,(ht y).1⟩,(ht y).2.2.2.mpr (plane_move C P _ he y hy)⟩
    exact le_antisymm hd (P.property.2.symm.trans_le (Submodule.finrank_mono hle))

end A056.Varifold
