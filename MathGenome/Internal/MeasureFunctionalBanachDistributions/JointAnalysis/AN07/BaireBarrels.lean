import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BaireBarrels
import Mathlib.Tactic.NormNum

open Set Filter
open scoped Pointwise Topology

namespace JointAnalysis.AN07

/-- Every Baire Hausdorff locally convex space is barrelled. -/
theorem baireBarrelled : BaireBarrelsSpec.baireBarrelled := by
  intro 𝕜 E _ _ _ _ _ _ _ _ hE A hA
  let := hE.1.1
  let := hE.1.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  obtain ⟨hc, ha, habs⟩ := hA
  let r (n : ℕ) : ℝ := n + 1
  have hr (n : ℕ) : 0 < r n := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have cover : (⋃ n : ℕ, r n • A) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨t, ht, hx⟩ := habs x
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htn : t ≤ r n := hn.le.trans (le_add_of_nonneg_right zero_le_one)
    exact mem_iUnion.mpr ⟨n, ha.enlarge_dilate ht htn (Subset.rfl : t • A ⊆ t • A) hx⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => hc.smul_of_ne_zero (hr n).ne') cover
  rw [interior_smul₀ (hr n).ne'] at hn
  obtain ⟨_, x, hx, rfl⟩ := hn
  -- Near zero, y is the midpoint of 2y + x and -x.
  have lim : Tendsto (fun y : E => (2 : ℝ) • y + x) (𝓝 0) (𝓝 x) := by
    have cont : Continuous (fun y : E => (2 : ℝ) • y + x) :=
      (continuous_const.smul continuous_id').add continuous_const
    simpa only [smul_zero, zero_add] using cont.tendsto 0
  have hneg := ha.1.neg_mem_iff.mpr (interior_subset hx)
  filter_upwards [lim.eventually (mem_interior_iff_mem_nhds.mp hx)] with y hy
  have h := ha.2 hy hneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rwa [← smul_add, add_neg_cancel_right, smul_smul, one_div, inv_mul_cancel₀
    (by norm_num : (2 : ℝ) ≠ 0), one_smul] at h

end JointAnalysis.AN07
