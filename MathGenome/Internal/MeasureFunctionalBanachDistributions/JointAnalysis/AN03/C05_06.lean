import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C05_06
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace JointAnalysis.AN03.C05_06

private theorem centered (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ => ⨍ y in Ioo (x-r) (x+r), ‖f y - f x‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with x hx
  have hm : ∀ᶠ r : ℝ in 𝓝[>] 0, x ∈ closedBall x (1 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by rw [one_mul]; exact le_of_lt hr)
  apply (hx (fun _ => x) (fun r => r) tendsto_id hm).congr
  intro r
  rw [Real.closedBall_eq_Icc]
  exact setAverage_congr Ioo_ae_eq_Icc.symm

theorem shrinking_sets : Specs.JointAnalysis.AN03.C05_06.shrinking_sets := by
  obtain ⟨D, hcount, hd⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨U, hDU, ho, hfin⟩ := D.exists_isOpen_lt_of_lt (μ := volume) ∞
    (by rw [hcount.measure_zero]; exact ENNReal.zero_lt_top)
  let f := Uᶜ.indicator (fun _ => (1 : ℝ))
  have hf : LocallyIntegrable f volume :=
    (locallyIntegrable_const _).indicator ho.measurableSet.compl
  obtain ⟨N, hN, hmN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (centered f hf))
  have hu := ho.measurableSet.union hmN
  have hsmall : volume (U ∪ N) < ∞ := by
    apply lt_of_le_of_lt (measure_union_le U N)
    rwa [hz, add_zero]
  refine ⟨f, measurable_const.indicator ho.measurableSet.compl, ?_, hf,
    (U ∪ N)ᶜ, hu.compl, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ Uᶜ <;> simp [f, h]
  · rw [measure_compl hu hsmall.ne, Real.volume_univ]
    exact tsub_pos_of_lt hsmall
  intro x hx
  have hxU : x ∈ Uᶜ := fun h => hx (Or.inl h)
  refine ⟨by_contra fun h => hx (Or.inr (hN h)), indicator_of_mem hxU _, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  let I := Ioo (x-r) (x+r)
  have hxi : x ∈ I := ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
  have hop : IsOpen (I ∩ U) := isOpen_Ioo.inter ho
  have hpos : 0 < volume (I ∩ U) :=
    hop.measure_pos volume ((hd.mono hDU).inter_open_nonempty I isOpen_Ioo ⟨x, hxi⟩)
  have hs : insert x (I ∩ U) ⊆ I := insert_subset hxi inter_subset_left
  refine ⟨insert x (I ∩ U), hop.measurableSet.insert x,
    hpos.trans_le (measure_mono (subset_insert _ _)),
    (measure_mono hs).trans_lt measure_Ioo_lt_top, mem_insert _ _, hs, ?_⟩
  rw [setAverage_congr (insert_ae_eq_self x (I ∩ U))]
  have he : ∀ᵐ y ∂volume, y ∈ I ∩ U → f y = 0 :=
    Eventually.of_forall fun y hy => indicator_of_notMem (notMem_compl_iff.mpr hy.2) _
  rw [setAverage_congr_fun (g := fun _ => (0 : ℝ)) hop.measurableSet he]
  simp

end JointAnalysis.AN03.C05_06
