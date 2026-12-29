import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_BOUNDARIES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_DISTANCE_DUAL
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Positivity
open Filter Topology ZeroAtInfty

namespace JointExpansions.AN13
noncomputable section
namespace Boundaries

private def w (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
private theorem pos (n : ℕ) : 0 < w n := by unfold w; positivity
private theorem total : HasSum w 1 := hasSum_geometric_two' 1

private theorem bound (x : C₀(ℕ, ℝ)) (n : ℕ) :
    ‖w n * x n‖ ≤ w n * ‖x‖ := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (pos n)]
  exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm n) (pos n).le

private theorem series (x : C₀(ℕ, ℝ)) : Summable (fun n => w n * x n) :=
  .of_norm_bounded (total.mul_right ‖x‖).summable (bound x)

private def lin : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑' n, w n * x n
  map_add' x y := by
    simp only [ZeroAtInftyContinuousMap.add_apply, mul_add]
    exact (series x).tsum_add (series y)
  map_smul' a x := by
    simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm (w _) a, tsum_mul_left]

private theorem linBound (x : C₀(ℕ, ℝ)) : ‖lin x‖ ≤ 1 * ‖x‖ :=
  (series x).hasSum.norm_le_of_bounded (total.mul_right ‖x‖) (bound x)

private def L := lin.mkContinuous 1 linBound

private theorem formula (x : C₀(ℕ, ℝ)) : HasSum (fun n => w n * x n) (L x) :=
  (series x).hasSum

private theorem strict (x : C₀(ℕ, ℝ)) (hx : ‖x‖ ≤ 1) : L x < 1 := by
  have ht := zero_at_infty x
  rw [cocompact_eq_atTop] at ht
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  refine hasSum_lt (i := i) (fun n => ?_) ?_ (formula x) total
  · exact mul_le_of_le_one_right (pos n).le
      ((le_abs_self (x n)).trans ((x.toBCF.norm_coe_le_norm n).trans hx))
  · exact mul_lt_of_lt_one_right (pos i) hi

private def trunc (N : ℕ) : C₀(ℕ, ℝ) :=
  ⟨⟨fun n => if n < N then 1 else 0, continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (ite_eq_right (not_lt.mpr hn)).symm⟩

private theorem truncBound (N : ℕ) : ‖trunc N‖ ≤ 1 := by
  change ‖(trunc N).toBCF‖ ≤ 1
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun n => ?_
  change ‖(if n < N then 1 else 0 : ℝ)‖ ≤ 1
  split <;> simp

private theorem evalTrunc (N : ℕ) : L (trunc N) = ∑ n ∈ Finset.range N, w n := by
  have h : HasSum (fun n => w n * trunc N n)
      (∑ n ∈ Finset.range N, w n * trunc N n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp [trunc, Finset.mem_range.mpr.mt hn]
  rw [(formula _).unique h]
  exact Finset.sum_congr rfl fun n hn => by simp [trunc, Finset.mem_range.mp hn]

private theorem limit : Tendsto (fun n => L (trunc n)) atTop (𝓝 1) := by
  simp_rw [evalTrunc]
  exact total.tendsto_sum_nat

private theorem normL : ‖L‖ = 1 := by
  refine le_antisymm (L.opNorm_le_bound zero_le_one linBound) (le_of_tendsto limit ?_)
  exact Eventually.of_forall fun n =>
    (le_abs_self _).trans ((L.le_opNorm (trunc n)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (truncBound n)))

private def f := (2 : ℝ) • trunc 1
private theorem evalF : L f = 1 := by
  simp [f, map_smul, evalTrunc, w]

private theorem distance : Metric.infDist f (L.ker : Set C₀(ℕ, ℝ)) = 1 := by
  refine le_antisymm ?_ ((distanceDual L.ker f).1.2
    ⟨L, normL.le, fun _ hv => hv, by rw [evalF, norm_one]⟩)
  have hi := limit.inv₀ (by exact one_ne_zero)
  rw [inv_one] at hi
  apply ge_of_tendsto hi
  filter_upwards [limit.eventually (lt_mem_nhds zero_lt_one)] with n hn
  change 0 < L (trunc n) at hn
  let e := (L (trunc n))⁻¹ • trunc n
  have hv : f - e ∈ L.ker := by
    change L (f - e) = 0
    rw [map_sub, evalF, show e = (L (trunc n))⁻¹ • trunc n from rfl, map_smul, smul_eq_mul, inv_mul_cancel₀ hn.ne', sub_self]
  apply (Metric.infDist_le_dist_of_mem (s := (L.ker : Set C₀(ℕ, ℝ))) hv).trans
  rw [dist_eq_norm, sub_sub_cancel]
  change ‖(L (trunc n))⁻¹ • trunc n‖ ≤ (L (trunc n))⁻¹
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
  exact mul_le_of_le_one_right (inv_pos.mpr hn).le (truncBound n)

end Boundaries
open Boundaries

theorem boundaries : Specs.JointExpansions.AN13.boundaries := by
  constructor
  · refine ⟨L, f, formula, normL, strict, ?_, evalF, ?_, L.isClosed_ker, ?_, distance, ?_⟩
    · intro n
      simp [f, trunc, Nat.lt_one_iff]
    · apply LinearMap.isCoatom_ker_of_surjective
      intro a
      refine ⟨a • f, ?_⟩
      change L (a • f) = a
      rw [map_smul, evalF, smul_eq_mul, mul_one]
    · change ¬ L f = 0
      rw [evalF]
      exact one_ne_zero
    · rintro ⟨v, hv, he⟩
      change L v = 0 at hv
      rw [distance] at he
      have h := strict (f - v) he.le
      rw [map_sub, evalF, hv, sub_zero] at h
      exact lt_irrefl _ h
  · let S : Set (ℝ × ℝ) := {p | p.2 = 0}
    have err (a : ℝ) : ‖((0, 1) : ℝ × ℝ) - (a, 0)‖ = max |a| 1 := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    have hd : Metric.infDist (0, 1) S = 1 := by
      have h0 : ((0, 0) : ℝ × ℝ) ∈ S := rfl
      refine le_antisymm ((Metric.infDist_le_dist_of_mem h0).trans ?_)
        ((Metric.le_infDist ⟨_, h0⟩).mpr ?_)
      · rw [dist_eq_norm, err]
        simp
      · rintro ⟨a,b⟩ hb
        change b = 0 at hb
        subst b
        rw [dist_eq_norm, err]
        exact le_max_right _ _
    have iffBest (p : ℝ × ℝ) :
        Specs.JointExpansions.AN13.IsBest (0, 1) S p ↔ p.2 = 0 ∧ |p.1| ≤ 1 := by
      obtain ⟨a,b⟩ := p
      change (b = 0 ∧ ‖((0,1) : ℝ × ℝ) - (a,b)‖ = Metric.infDist (0,1) S) ↔
        b = 0 ∧ |a| ≤ 1
      apply and_congr_right
      intro hb
      subst b
      rw [hd, err, max_eq_right_iff]
    exact ⟨hd, iffBest, (0,0), (1,0), by simp, (iffBest _).mpr (by simp),
      (iffBest _).mpr (by simp)⟩

end
end JointExpansions.AN13
