import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
namespace FourVolumeAnalysis.AN04

theorem exceptionalGrowth (U : ℝ → ℝ) (hc : ContinuousOn U (Ici 1))
    (hm : MonotoneOn U (Ici 1)) (hu : ∀ r ∈ Ici (1 : ℝ), 1 ≤ U r) :
    MeasurableSet {r : ℝ | 1 ≤ r ∧ 2 * U r < U (r + 1 / U r)} ∧
    volume {r : ℝ | 1 ≤ r ∧ 2 * U r < U (r + 1 / U r)} ≤ 2 := by
  have hp : ∀ r ∈ Ici (1 : ℝ), 0 < U r :=
    fun r hr => lt_of_lt_of_le zero_lt_one (hu r hr)
  have hs : MapsTo (fun r => r + 1 / U r) (Ici 1) (Ici 1) :=
    fun r hr => le_trans (mem_Ici.mp hr) (le_add_of_nonneg_right
      (one_div_pos.mpr (hp r hr)).le)
  constructor
  · have hshift : ContinuousOn (fun r => r + 1 / U r) (Ici 1) :=
      continuousOn_id.add (continuousOn_const.div hc fun r hr => (hp r hr).ne')
    have hd : ContinuousOn (fun r => U (r + 1 / U r) - 2 * U r) (Ici 1) :=
      (hc.comp hshift hs).sub (continuousOn_const.mul hc)
    have hclosed := hd.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Iic (a := 0))
    convert (measurableSet_Ici (a := (1 : ℝ))).diff hclosed.measurableSet using 1
    ext r
    simp only [mem_ofPred_eq, mem_sdiff, mem_Ici, mem_inter_iff, mem_preimage,
      mem_Iic, sub_nonpos, not_and, not_le]
    tauto
  · let S (k : ℕ) := Ici (1 : ℝ) ∩ U ⁻¹' Ici (2 ^ (k + 1))
    let b (k : ℕ) := sInf (S k)
    let J (k : ℕ) := Ico (b k - 1 / 2 ^ k) (b k)
    have cover : {r : ℝ | 1 ≤ r ∧ 2 * U r < U (r + 1 / U r)} ⊆ ⋃ k, J k := by
      rintro r ⟨hr, he⟩
      obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (hu r hr) (by norm_num : (1 : ℝ) < 2)
      -- An exceptional point supplies a witness that the threshold is reached.
      have hw : r + 1 / U r ∈ S k := by
        refine ⟨hs hr, ?_⟩
        change 2 ^ (k + 1) ≤ U (r + 1 / U r)
        rw [pow_succ]
        linarith
      have hbd : BddBelow (S k) := ⟨1, fun _ hx => hx.1⟩
      have hb : b k ∈ S k :=
        (hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).csInf_mem ⟨_, hw⟩ hbd
      refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · exact sub_le_iff_le_add.mpr ((csInf_le hbd hw).trans
          (add_le_add_right (one_div_le_one_div_of_le (by positivity) hk) r))
      · by_contra! h
        exact hk'.not_ge (le_trans (mem_Ici.mp hb.2) (hm hb.1 hr h))
    refine (measure_mono cover).trans ((measure_iUnion_le J).trans ?_)
    have hlen (k : ℕ) : volume (J k) = (2⁻¹ : ℝ≥0∞) ^ k := by
      unfold J
      rw [Real.volume_Ico, sub_sub_cancel, one_div, ← inv_pow,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    simp_rw [hlen]
    exact ENNReal.tsum_geometric_two.le

end FourVolumeAnalysis.AN04
