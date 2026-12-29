import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CompactFiberMass
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace A056
namespace CompactFiberMass
variable {n k : ℕ}

/-- Unnormalized content using open covers with a strict diameter bound. -/
def openContent (l : ℕ) (δ : ℝ≥0∞) (A : Set (E n)) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set (E n)) (_ : A ⊆ ⋃ i, U i)
    (_ : ∀ i, IsOpen (U i) ∧ ediam (U i) < δ), ∑' i, diameterCost l (U i)

private lemma enlarge (l : ℕ) {A : Set (E n)} {δ ε : ℝ≥0∞}
    (h : ediam A < δ) (he : 0 < ε) :
    ∃ V, A ⊆ V ∧ IsOpen V ∧ ediam V < δ ∧
      diameterCost l V ≤ diameterCost l A + ε := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, Subset.rfl, isOpen_empty, h, le_self_add⟩
  have ht : Tendsto (fun r : ℝ≥0 => ediam A + 2 * (r : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (ediam A)) := by
    have hc : Continuous (fun r : ℝ≥0 => ediam A + 2 * (r : ℝ≥0∞)) :=
      continuous_const.add (ENNReal.continuous_const_mul (by simp) |>.comp ENNReal.continuous_coe)
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hp := ENNReal.lt_add_right (ENNReal.pow_lt_top (n := l) h.lt_top).ne he.ne'
  obtain ⟨r, hr, hd, hc⟩ := ((eventually_mem_nhdsWithin).and
    ((ht.eventually (gt_mem_nhds h)).and ((((ENNReal.continuous_pow l).tendsto _).comp ht).eventually (gt_mem_nhds hp)))).exists
  refine ⟨thickening r A, fun x hx => mem_thickening_iff.mpr
    ⟨x, hx, by rw [dist_self]; exact hr⟩, isOpen_thickening,
    (ediam_thickening_le r).trans_lt hd, ?_⟩
  simp only [diameterCost, ENNReal.rpow_natCast, iSup_le_iff]
  intro _
  exact (ENNReal.pow_le_pow_left (ediam_thickening_le r)).trans
    (hc.le.trans (add_le_add_left (le_iSup (fun _ : A.Nonempty => ediam A ^ l) hA) _))

lemma usc (l : ℕ) (δ : ℝ≥0∞) {K : Set (E n)} {f : E n → E k}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    UpperSemicontinuous (fun y => openContent l δ (fiber K f y)) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro b
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  simp only [mem_preimage, mem_Iio, openContent, iInf_lt_iff] at hy ⊢
  obtain ⟨U, hcov, hU, hb⟩ := hy
  have hclosed := ((hK.diff (isOpen_iUnion fun i => (hU i).1)).image_of_continuousOn
    (hf.mono sdiff_subset)).isClosed
  refine ⟨_, ?_, hclosed.isOpen_compl, ?_⟩
  · intro z hz
    simp only [mem_preimage, mem_Iio, iInf_lt_iff]
    refine ⟨U, ?_, hU, hb⟩
    intro x hx
    exact Classical.byContradiction fun hn => hz ⟨x, ⟨hx.1, hn⟩, hx.2⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx.2 (hcov ⟨hx.1, hxy⟩)

lemma measure_eq (l : ℕ) (A : Set (E n)) :
    Measure.hausdorffMeasure l A = ⨆ j : ℕ, openContent l (j : ℝ≥0∞)⁻¹ A := by
  rw [Measure.hausdorffMeasure_apply]
  apply le_antisymm
  · refine iSup₂_le fun δ hδ => ?_
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    refine le_iSup_of_le j ?_
    unfold openContent
    refine le_iInf₂ fun U hU => le_iInf fun hd => ?_
    exact iInf₂_le_of_le U hU (iInf_le_of_le (fun i => ((hd i).2.trans hj).le) le_rfl)
  · refine iSup_le fun j => ?_
    obtain ⟨r, hr, hj⟩ := exists_between (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top j))
    refine le_iSup₂_of_le r hr (le_iInf₂ fun U hU => le_iInf fun hd => ?_)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨e, he, hsum⟩ := ENNReal.exists_pos_sum_of_countable'
      (ENNReal.coe_pos.mpr hε).ne' ℕ
    choose V hsub ho hv hc using fun i => enlarge l ((hd i).trans_lt hj) (he i)
    unfold openContent
    refine iInf₂_le_of_le V (hU.trans (iUnion_mono hsub))
      (iInf_le_of_le (fun i => And.intro (ho i) (hv i)) ?_)
    refine (ENNReal.tsum_le_tsum hc).trans ?_
    rw [ENNReal.tsum_add]
    exact add_le_add le_rfl hsum.le

end CompactFiberMass

theorem measurable_compact_fiber_mass {n k : ℕ} (l : ℕ) {K : Set (E n)} {f : E n → E k}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    Measurable (fun y => H l (fiber K f y)) := by
  simp only [H, Measure.smul_apply, smul_eq_mul, CompactFiberMass.measure_eq]
  exact measurable_const.mul (Measurable.iSup fun j =>
    (CompactFiberMass.usc l (j : ℝ≥0∞)⁻¹ hK hf).measurable)

end A056
