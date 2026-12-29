import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LipschitzImageMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ImageEstimate
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace A056

variable {m n : ℕ} {U B : Set (E m)} {f : E m → E n} {L : ℝ≥0}

theorem H_image_eq_zero_of_lipschitzOnWith (hf : LipschitzOnWith L f U) (hB : B ⊆ U)
    (h : euclideanVolume m B = 0) : H m (f '' B) = 0 := by
  have bound := H_image_le_lipschitz (hf.mono hB) (Nat.cast_nonneg m)
  rw [H_eq_euclideanVolume, h, mul_zero] at bound
  exact le_zero_iff.mp bound

theorem H_image_eq_zero_of_locallyLipschitzOn (hf : LocallyLipschitzOn U f) (hB : B ⊆ U)
    (h : euclideanVolume m B = 0) : H m (f '' B) = 0 := by
  have localCover : ∀ x ∈ B, ∃ V ∈ 𝓝[B] x, H m (f '' V) = 0 := by
    intro x hx
    obtain ⟨K, V, hv, hK⟩ := (hf.mono hB) hx
    exact ⟨V ∩ B, inter_mem hv self_mem_nhdsWithin,
      H_image_eq_zero_of_lipschitzOnWith hK inter_subset_left
        (measure_mono_null inter_subset_right h)⟩
  choose! V hV hnull using localCover
  obtain ⟨t, ht, hc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin hV
  apply measure_mono_null (image_mono (f := f) hcover)
  simp only [image_iUnion]
  exact (measure_biUnion_null_iff hc).2 fun x hx => hnull x (ht hx)

private theorem nullMeasurableSet_image_of_finite_volume (hf : LocallyLipschitzOn U f) (hB : B ⊆ U)
    (h : MeasurableSet B) (hfin : euclideanVolume m B ≠ ∞) :
    NullMeasurableSet (f '' B) (H m) := by
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  choose K hK hc herr using fun i => h.exists_isCompact_sdiff_lt hfin (hu i).1.ne'
  have hsub : (⋃ i, K i) ⊆ B := iUnion_subset hK
  have hz : euclideanVolume m (B \ ⋃ i, K i) = 0 := by
    apply le_zero_iff.mp
    exact ge_of_tendsto' hlim fun i =>
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K i))).trans (herr i).le
  have hm : MeasurableSet (f '' (⋃ i, K i)) := by
    rw [image_iUnion]
    exact MeasurableSet.iUnion fun i =>
      ((hc i).image_of_continuousOn (hf.continuousOn.mono ((hK i).trans hB))).measurableSet
  have hn := H_image_eq_zero_of_locallyLipschitzOn hf (sdiff_subset.trans hB) hz
  rw [← union_sdiff_cancel hsub, image_union]
  exact hm.nullMeasurableSet.union_null hn

theorem nullMeasurableSet_image_of_locallyLipschitzOn (hf : LocallyLipschitzOn U f)
    (hB : B ⊆ U) (h : NullMeasurableSet B (euclideanVolume m)) :
    NullMeasurableSet (f '' B) (H m) := by
  obtain ⟨A, hA, hm, heq⟩ := h.exists_measurable_subset_ae_eq
  have hn := H_image_eq_zero_of_locallyLipschitzOn hf (sdiff_subset.trans hB)
    (ae_eq_set.mp heq).2
  rw [← union_sdiff_cancel hA, image_union]
  refine NullMeasurableSet.union_null ?_ hn
  have hcover : A = ⋃ i, A ∩ spanningSets (euclideanVolume m) i := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [hcover, image_iUnion]
  exact NullMeasurableSet.iUnion fun i =>
    nullMeasurableSet_image_of_finite_volume hf (inter_subset_left.trans (hA.trans hB))
      (hm.inter (measurableSet_spanningSets _ i))
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ i)).ne

theorem nullMeasurableSet_image_of_lipschitzOnWith (hf : LipschitzOnWith L f U)
    (hB : B ⊆ U) (h : NullMeasurableSet B (euclideanVolume m)) :
    NullMeasurableSet (f '' B) (H m) :=
  nullMeasurableSet_image_of_locallyLipschitzOn
    (fun _ _ => ⟨L, U, self_mem_nhdsWithin, hf⟩) hB h

end A056
