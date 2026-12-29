import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C01_DENSITY_BOUNDS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_HAUSDORFF
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.DensityUpper

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace A056
variable {n m : ℕ} {S F : Set (E n)} {a : ℝ≥0∞} {b : ℝ}

namespace DensityBounds

private lemma piece (ha : a < ∞) (hs : F ⊆ S)
    (h : ∀ x ∈ F, ∀ r ∈ Ioo 0 b, setDensityRatio m S x r ≤ a)
    (U : Set (E n)) (hd : ediam U < ENNReal.ofReal b) :
    H m (F ∩ U) ≤ a * ω m * diameterCost m U := by
  rcases (F ∩ U).eq_empty_or_nonempty with hem | ⟨x, hx, hu⟩
  · simp [hem]
  have hf := hd.trans_le le_top
  have hb := ENNReal.ofReal_pos.mp (bot_le.trans_lt hd)
  have hb' : (ediam U).toReal < b := by
    simpa [ENNReal.toReal_ofReal hb.le] using
      (ENNReal.toReal_lt_toReal hf.ne ENNReal.ofReal_ne_top).mpr hd
  have ht := ENNReal.Tendsto.const_mul (a := a * ω m)
    (ENNReal.Tendsto.pow (n := m) (ENNReal.tendsto_ofReal
      (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (ediam U).toReal) (𝓝 (ediam U).toReal))))
    (.inr (ENNReal.mul_ne_top ha.ne (ω_lt_top m).ne))
  simp only [id_eq, ENNReal.ofReal_toReal hf.ne] at ht
  refine le_trans (b := a * ω m * ediam U ^ m) ?_ ?_
  · apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb')]
      with r hr hrb
    have hr' : (ediam U).toReal < r := hr
    have hr0 := ENNReal.toReal_nonneg.trans_lt hr'
    have sub : F ∩ U ⊆ S ∩ ball x r := by
      intro y hy
      refine ⟨hs hy.1, mem_ball.mpr ?_⟩
      rw [dist_edist]
      exact (ENNReal.toReal_mono hf.ne (edist_le_ediam_of_mem hy.2 hu)).trans_lt hr'
    rw [mul_assoc]
    exact (measure_mono sub).trans ((ENNReal.div_le_iff
      (mul_ne_zero (ω_pos m).ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr0).ne'))
      (ENNReal.mul_ne_top (ω_lt_top m).ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mp
      (h x hx r ⟨hr0, hrb⟩))
  · unfold diameterCost
    rw [ENNReal.rpow_natCast]
    simp [show U.Nonempty from ⟨x, hu⟩]

private lemma null (ha : 0 < a) (ha' : a < (2 ^ m)⁻¹) (hb : 0 < b)
    (hs : F ⊆ S) (hf : H m F < ∞)
    (h : ∀ x ∈ F, ∀ r ∈ Ioo 0 b, setDensityRatio m S x r ≤ a) :
    H m F = 0 := by
  have hlt : a * ω m < c m := by
    rw [c_natCast, div_eq_mul_inv, mul_comm (ω m)]
    exact ENNReal.mul_lt_mul_left (ω_pos m).ne' (ω_lt_top m).ne ha'
  have hfin := hlt.trans (c_lt_top _)
  have hp := mul_ne_zero ha.ne' (ω_pos m).ne'
  let δ := ENNReal.ofReal (b / 2)
  have hd : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hb)
  have hδ : δ < ENNReal.ofReal b := ENNReal.ofReal_lt_ofReal_iff hb |>.mpr (half_lt_self hb)
  have step : H m F / (a * ω m) ≤ H m F / c m := by
    refine le_trans (b := HContent m δ F / c m) ?_ ?_
    · unfold HContent
      rw [div_eq_mul_inv (c m * _), mul_comm (c m), mul_assoc, ENNReal.mul_inv_cancel (c_pos _).ne' (c_lt_top _).ne, mul_one]
      refine le_iInf fun U => le_iInf fun hU => le_iInf fun hdiam => ?_
      rw [ENNReal.div_le_iff hp hfin.ne, mul_comm, ← ENNReal.tsum_mul_left]
      calc
        H m F ≤ H m (⋃ i, F ∩ U i) := measure_mono (by
          rw [← inter_iUnion]; exact subset_inter Subset.rfl hU)
        _ ≤ ∑' i, H m (F ∩ U i) := measure_iUnion_le _
        _ ≤ _ := ENNReal.tsum_le_tsum fun i => piece (ha'.trans_le le_top) hs h
          (U i) ((hdiam i).trans_lt hδ)
    · apply ENNReal.div_le_div_right
      rw [H_eq_iSup_HContent]
      exact le_iSup₂_of_le δ hd le_rfl
  by_contra hn
  rw [div_eq_mul_inv, div_eq_mul_inv] at step
  exact step.not_gt (ENNReal.mul_lt_mul_right hn hf.ne (ENNReal.inv_lt_inv.mpr hlt))

private lemma level (hl : IsLocallyFiniteMeasure ((H m).restrict S))
    (ha : 0 < a) (ha' : a < (2 ^ m)⁻¹) :
    ∀ᵐ x ∂(H m).restrict S, a ≤ setUpperDensity m S x := by
  let D := {x | setUpperDensity m S x < a}
  have hD : MeasurableSet D :=
    measurableSet_lt (RadonRestriction.measurableSetUpper hl) measurable_const
  let F := fun k j : ℕ => (ball (0 : E n) k ∩ S) ∩
    {x | ∀ r ∈ Ioo (0 : ℝ) (1 / (j + 1 : ℝ)), setDensityRatio m S x r ≤ a}
  have hz (k j : ℕ) : H m (F k j) = 0 := by
    refine null ha ha' (b := 1 / (j + 1 : ℝ)) (by positivity)
      (fun _ hx => hx.1.2) ?_ (fun _ hx => hx.2)
    refine (measure_mono (inter_subset_left (s := ball (0 : E n) k ∩ S))).trans_lt ?_
    rw [← Measure.restrict_apply measurableSet_ball]
    exact measure_ball_lt_top
  rw [ae_iff]
  simp only [not_le]
  change (H m).restrict S D = 0
  rw [Measure.restrict_apply hD]
  refine measure_mono_null (t := ⋃ k, ⋃ j, F k j) ?_
    (measure_iUnion_null fun k => measure_iUnion_null (hz k))
  intro x hx
  have hd : setUpperDensity m S x < a := hx.1
  rw [setUpperDensity, (nhdsGT_basis (0 : ℝ)).limsup_eq_iInf_iSup] at hd
  obtain ⟨d, hd⟩ := iInf_lt_iff.mp hd
  obtain ⟨hd0, hd⟩ := iInf_lt_iff.mp hd
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd0
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, ⟨mem_ball.mpr hk, hx.2⟩, ?_⟩⟩
  intro r hr
  exact (le_iSup₂_of_le r (show r ∈ Ioo (0 : ℝ) d from ⟨hr.1, hr.2.trans hj⟩)
    le_rfl).trans hd.le

theorem lower (hl : IsLocallyFiniteMeasure ((H m).restrict S)) :
    ∀ᵐ x ∂(H m).restrict S, (2 ^ m)⁻¹ ≤ setUpperDensity m S x := by
  have hp : 0 < ((2 : ℝ≥0∞) ^ m)⁻¹ := ENNReal.inv_pos.mpr (by finiteness)
  obtain ⟨u, -, hu, ht⟩ := exists_seq_strictMono_tendsto' hp
  filter_upwards [ae_all_iff.mpr (fun k => level hl (hu k).1 (hu k).2)] with x hx
  exact le_of_tendsto' ht hx

end DensityBounds

theorem density_bounds {n m : ℕ} {S : Set (E n)} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hS : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S)
    (hl : IsLocallyFiniteMeasure ((H m).restrict S)) :
    ∀ᵐ x ∂(H m).restrict S,
      (2 ^ m)⁻¹ ≤ setUpperDensity m S x ∧ setUpperDensity m S x ≤ 1 :=
  (DensityBounds.lower hl).and (DensityUpper.upper hm hmn hS hl)

end A056
