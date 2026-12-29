import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableHull
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GraphAtlas

open MeasureTheory Set Metric
open scoped ENNReal

namespace A056

theorem rectifiableHull : RectifiableHullSpec.rectifiableHull := by
  intro m n S hS hl
  let V := fun k : ℕ => ball (0 : E n) (k : ℝ)
  have cover : S ⊆ ⋃ k, V k := by
    simp [V, iUnion_ball_nat]
  have fin (k : ℕ) : H m (S ∩ V k) ≠ ∞ := by
    rw [inter_comm, ← Measure.restrict_apply (show MeasurableSet (V k) from measurableSet_ball)]
    exact measure_ball_lt_top.ne
  have window (W : Set (E n)) (hW : MeasurableSet W) :
      H m (toMeasurable (H m) S ∩ W) = H m (S ∩ W) :=
    Measure.measure_toMeasurable_inter_of_cover hW cover fin
  refine ⟨_, subset_toMeasurable _ _, measurableSet_toMeasurable _ _, ?_, ?_, window⟩
  · -- Extend each chart so its whole image is a countable union of compact sets.
    obtain ⟨D, f, hL, hnull⟩ := hS
    choose L hf using hL
    choose g hg using fun i => LipschitzExtension.extendVector (hf i)
    let U := ⋃ i, g i '' univ
    have measurable : MeasurableSet U := by
      apply MeasurableSet.iUnion
      intro i
      rw [image_univ]
      obtain ⟨K, hK, he⟩ := isSigmaCompact_range (hg i).1.continuous
      rw [← he]
      exact MeasurableSet.iUnion fun k => (hK k).measurableSet
    have sub : (⋃ i, f i '' D i) ⊆ U := by
      apply iUnion_mono
      intro i
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, mem_univ _, (hg i).2.1 hx⟩
    refine ⟨fun _ => univ, g, fun i => ⟨_, (hg i).1.lipschitzOnWith⟩, ?_⟩
    change H m (toMeasurable (H m) S \ U) = 0
    rw [sdiff_eq, window _ measurable.compl]
    exact measure_mono_null (sdiff_subset_sdiff_right sub) hnull
  · rw [Measure.restrict_toMeasurable_of_cover cover fin]
    exact hl

end A056
