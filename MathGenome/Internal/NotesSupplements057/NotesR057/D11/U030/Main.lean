import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U030.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U030.Translates

/-! R057-D11-030. The disjoint translates would have equal Lebesgue mass. -/
open Set MeasureTheory D11.Ch03
open Specs.D11.Ch03.LebesgueMeasures
open scoped ENNReal

namespace NotesR057.D11.U030

private theorem selectorSet_nonmeasurable (d : ℕ) [NeZero d] (V : Set ℝ)
    (hV : Vitali.IsSelector V) :
    ¬ MeasurableSet[lebesgueSpace_value d] (selectorSet d V) := by
  intro hm
  obtain ⟨_, _, _, _, hd, hc, hb⟩ := translates d V hV
  let : MeasurableSpace (Point d) := lebesgueSpace_value d
  let μ : Measure (Point d) := lebesgue_value d
  have ht (q : Vitali.BoundedRational) :
      MeasurableSet (translated d V q) ∧ μ (translated d V q) = μ (selectorSet d V) := by
    simpa [translated, μ] using
      TranslationDilation.lebesgue_affine d (shift d q) 1 (selectorSet d V) hm
  have hsum : μ (⋃ q, translated d V q) =
      ∑' _ : Vitali.BoundedRational, μ (selectorSet d V) := by
    rw [measure_iUnion hd (fun q => (ht q).1)]
    exact tsum_congr fun q => (ht q).2
  have box (a b : ℝ) : μ (closedBox (fun _ : Fin d => a) (fun _ => b)) =
      ENNReal.ofReal (b - a) ^ d := by
    simpa [μ, endpointBox, closedBox, boxContent] using
      LebesgueMeasures.lebesgue_box d (fun _ => a) (fun _ => b)
        (fun _ => true) (fun _ => true)
  by_cases hz : μ (selectorSet d V) = 0
  · have hlo := measure_mono (μ := μ) hc
    unfold cube at hlo
    rw [box, hsum, hz, tsum_zero] at hlo
    simp at hlo
  · have hup := measure_mono (μ := μ) hb
    rw [hsum, ENNReal.tsum_const_eq_top_of_ne_zero hz, box] at hup
    exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).not_ge hup

theorem zeroDilationCounterexample :
    Specs.NotesR057.D11.U030.zeroDilationCounterexample := by
  intro d _
  obtain ⟨V, hV⟩ := Vitali.selector_exists
  obtain ⟨_, _, hne, hsub, _⟩ := translates d V hV
  have hn := selectorSet_nonmeasurable d V hV
  refine ⟨selectorSet d V, hne, hsub, hn,
    fun h => hn (LebesgueMeasures.borel_le_lebesgue d _ h), ?_⟩
  intro a
  refine ⟨?_, TranslationDilation.zero_image_measurable_null d a (selectorSet d V)⟩
  exact ((TranslationDilation.zero_image d a (selectorSet d V)).resolve_left
    (fun h => hne.ne_empty h.1)).2

end NotesR057.D11.U030
