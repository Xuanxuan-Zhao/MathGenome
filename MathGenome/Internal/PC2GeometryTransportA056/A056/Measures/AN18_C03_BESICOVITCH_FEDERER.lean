import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_BESICOVITCH_FEDERER
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PureProjection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PositiveProjection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_RECTIFIABLE_STRUCTURE

open MeasureTheory Set Filter
open scoped ENNReal

namespace A056.BesicovitchFederer

variable {m n : ℕ} {A B : Set (E n)}

private lemma rect_subset (h : B ⊆ A) (hr : CountablyRectifiable m A) :
    CountablyRectifiable m B := by
  obtain ⟨D,f,hl,hz⟩ := hr
  exact ⟨D,f,hl,measure_mono_null (sdiff_subset_sdiff_left h) hz⟩

private lemma completed
    (ha : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A)
    (hf : H m A < ∞) : NullMeasurableSet A (H m) := by
  have : IsFiniteMeasure ((H m).restrict A) := isFiniteMeasure_restrict.mpr hf.ne
  obtain ⟨T,hs,ht,hz,_⟩ := RadonRestriction.representative ha inferInstance
  exact ht.nullMeasurableSet.congr ((ae_le_set.mpr hz).antisymm (Eventually.of_forall hs))

private lemma carath (ha : NullMeasurableSet A (H m)) :
    MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A :=
  (OuterMeasure.isCaratheodory_iff _).mpr fun T => (measure_inter_add_sdiff₀ T ha).symm

private lemma incompatible {V : G n m}
    (hp : ∀ᵐ Q ∂planeLaw V, 0 < H m (Q.val '' A))
    (hz : ∀ᵐ Q ∂planeLaw V, H m (Q.val '' A) = 0) : False := by
  obtain ⟨Q,hq,hq'⟩ := (hp.and hz).exists
  exact hq.ne' hq'

theorem pure_iff : BesicovitchFedererSpec.pure_iff := by
  intro m n hm hn A ha hf V
  refine ⟨fun hp => pureProjection hm hn ha hf hp V, ?_⟩
  intro hz
  obtain ⟨R,U,hr,_,_,he,hR,hU⟩ :=
    RectifiableStructure.decomposition hm hn.le (completed ha hf) hf
  have hs : R ⊆ A := he ▸ (subset_union_left : R ⊆ R ∪ U)
  have h0 : H m R = 0 := by
    by_contra h
    apply incompatible (positiveProjection hm hn hr hR (pos_of_ne_zero h) V)
    filter_upwards [hz] with Q hq
    exact measure_mono_null (image_mono hs) hq
  intro T ht
  rw [← he, union_inter_distrib_right]
  exact measure_union_null (measure_mono_null inter_subset_left h0) (hU T ht)

/-- Extract a positive finite piece before passing to the completed Borel measure. -/
theorem positive : BesicovitchFedererSpec.positive := by
  intro m n hm hn A ha hr hp V
  obtain ⟨C,hc,hz,charts⟩ := RectifiableStructure.parametrizations hm hn.le hr 1 one_pos
  have hex : ∃ T ∈ C, 0 < H m (A ∩ T) := by
    by_contra! h
    have h0 : H m (A ∩ ⋃₀ C) = 0 := by
      rw [sUnion_eq_biUnion, inter_iUnion]
      simp only [inter_iUnion]
      exact (measure_biUnion_null_iff hc).mpr fun T ht => le_zero_iff.mp (h T ht)
    exact hp.ne' (by simpa only [inter_union_sdiff] using measure_union_null h0 hz)
  obtain ⟨T,ht,hpos⟩ := hex
  obtain ⟨K,f,L,_,hk,hl,rfl,_⟩ := charts T ht
  have hfin : H m (A ∩ f '' K) < ∞ := by
    apply (measure_mono inter_subset_right).trans_lt
    apply (H_image_le_lipschitz hl.lipschitzOnWith (Nat.cast_nonneg m)).trans_lt
    apply ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg m) ENNReal.coe_ne_top)
    rw [H_eq_euclideanVolume]
    exact hk.measure_lt_top
  have hmeas := completed (ha.inter (carath (m := m)
    (hk.image hl.continuous).measurableSet.nullMeasurableSet)) hfin
  filter_upwards [positiveProjection hm hn hmeas (rect_subset inter_subset_left hr) hpos V]
    with Q hq
  exact hq.trans_le (measure_mono (image_mono inter_subset_left))

theorem rectifiable_iff : BesicovitchFedererSpec.rectifiable_iff := by
  intro m n hm hn A ha hf V
  constructor
  · intro hr B hs hb hp
    exact positive hm hn hb (rect_subset hs hr) hp V
  intro h
  obtain ⟨R,U,_,hu,_,he,hR,hU⟩ :=
    RectifiableStructure.decomposition hm hn.le (completed ha hf) hf
  have hs : U ⊆ A := he ▸ (subset_union_right : U ⊆ R ∪ U)
  have hz : H m U = 0 := by
    by_contra h0
    exact incompatible (h U hs (carath hu) (pos_of_ne_zero h0))
      (pureProjection hm hn (carath hu) ((measure_mono hs).trans_lt hf) hU V)
  obtain ⟨D,f,hl,hcover⟩ := hR
  refine ⟨D,f,hl,?_⟩
  rw [← he, union_sdiff_distrib]
  exact measure_union_null hcover (measure_mono_null sdiff_subset hz)

end A056.BesicovitchFederer
