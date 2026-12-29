import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U159.Main
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

open MeasureTheory Set D11.Ch14.ScalarIntegration D11.Ch14.TotalVariation
open scoped ENNReal

namespace NotesR057.D11.U159

/-- R057-D11-159. Both components of the alternative decomposition diverge. -/
theorem zeroDifference : Specs.NotesR057.D11.U159.zeroDifference := by
  unfold Specs.NotesR057.D11.U159.zeroDifference
  intro μ η ν f
  have hm : Measurable f := measurable_const.div measurable_id
  have hv : totalVariation ν = 0 := VectorMeasure.variation_zero
  have hs : signedIntegrable ν f := by
    rw [signedIntegrable_iff, hv]
    exact ⟨hm, integrable_zero_measure⟩
  have hn : ¬ Integrable f μ := by
    intro h
    have hi : IntervalIntegrable f volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h
    simp [f, one_div, intervalIntegrable_inv_iff] at hi
  refine ⟨inferInstance, (sub_self μ.toSignedMeasure).symm, hm, by simp [hv],
    ⟨hs, ?_⟩, ?_, hn, hn⟩
  · rw [signed_decomposition_independent ν f hs 0 0 (by simp [ν])
      integrable_zero_measure integrable_zero_measure, sub_self]
  · exact top_unique (le_of_not_gt fun h => hn ⟨hm.aestronglyMeasurable, h⟩)

end NotesR057.D11.U159
