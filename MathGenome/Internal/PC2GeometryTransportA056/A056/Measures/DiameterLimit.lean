import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HausdorffData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056

variable {X : Type*} [EMetricSpace X]

theorem HContent_antitone (s : ℝ) (A : Set X) :
    Antitone (fun δ => HContent s δ A) := by
  intro δ ε h
  unfold HContent
  exact mul_le_mul_of_nonneg_left (iInf_mono fun U => iInf_mono fun _ =>
    iInf_mono' fun hU => ⟨fun i => (hU i).trans h, le_rfl⟩) zero_le

variable [MeasurableSpace X] [BorelSpace X]

theorem H_eq_iSup_HContent (s : ℝ) (A : Set X) :
    H s A = ⨆ δ > 0, HContent s δ A := by
  simp only [H, Measure.smul_apply, smul_eq_mul, Measure.hausdorffMeasure_apply,
    ENNReal.mul_iSup, HContent, diameterCost]

theorem tendsto_HContent {s : ℝ} (_hs : 0 ≤ s) (A : Set X) :
    Tendsto (fun δ => HContent s δ A) (𝓝[>] 0) (𝓝 (H s A)) := by
  rw [H_eq_iSup_HContent]
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hb
    obtain ⟨hrpos, hbr⟩ := lt_iSup_iff.mp hr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hrpos)] with δ hδ
    exact hbr.trans_le (HContent_antitone s A (le_of_lt hδ))
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact lt_of_le_of_lt (le_iSup₂_of_le δ hδ le_rfl) hb

theorem H_isMetric {s : ℝ} (_hs : 0 ≤ s) :
    (H (X := X) s).toOuterMeasure.IsMetric := by
  have hm : (Measure.hausdorffMeasure (X := X) s).toOuterMeasure.IsMetric := by
    rw [Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
    exact OuterMeasure.mkMetric'_isMetric _
  intro A B h
  have he := hm A B h
  simp only [Measure.coe_toOuterMeasure] at he ⊢
  simp only [H, Measure.smul_apply, smul_eq_mul, he, mul_add]

theorem H_borel_le_caratheodory {s : ℝ} (hs : 0 ≤ s) :
    borel X ≤ (H (X := X) s).toOuterMeasure.caratheodory :=
  (H_isMetric hs).borel_le_caratheodory

theorem H_borel_hull {s : ℝ} (_hs : 0 ≤ s) (A : Set X) :
    ∃ B : Set X, A ⊆ B ∧ MeasurableSet B ∧ H s B = H s A :=
  ⟨toMeasurable (H s) A, subset_toMeasurable _ _, measurableSet_toMeasurable _ _,
    measure_toMeasurable _⟩

theorem H_zero : H (X := X) 0 = Measure.count := by
  have hc : c 0 = 1 := by simp [c]
  have hf (t : Finset X) : H 0 (t : Set X) = t.card := by
    rw [← sum_measure_singleton]
    simp [H, hc, Measure.hausdorffMeasure_zero_singleton]
  ext A
  rcases A.finite_or_infinite with h | h
  · rw [Measure.count_apply_finite A h, ← hf, Set.Finite.coe_toFinset]
  · rw [Measure.count_apply_infinite h]
    refine top_unique (le_of_tendsto' ENNReal.tendsto_nat_nhds_top fun n => ?_)
    obtain ⟨t, ht, rfl⟩ := h.exists_subset_card_eq n
    rw [← hf]
    exact measure_mono ht

end A056
