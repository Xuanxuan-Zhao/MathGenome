import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.MultiplicationConstant
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_STIRLING
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Intervals

open Real Filter Topology Finset
open private remLog rem_bounds
  log_rec from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_STIRLING

namespace JointExpansions.AN14

private noncomputable def err (a u : ℝ) :=
  log (Gamma (u+a)) - ((u+a-1/2)*log u - u + log (2*π)/2)

private lemma shift (a : ℝ) : Tendsto (err a) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => u+a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hr : Tendsto (fun u : ℝ => remLog (u+a)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ)))
      (show Tendsto (fun u : ℝ => 1/(12*(u+a))) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (ht.const_mul_atTop (by norm_num))) ?_ ?_
    · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with u hu
      exact le_trans (by positivity) (rem_bounds hu).1
    · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with u hu
      exact (rem_bounds hu).2
  have hl : Tendsto (fun u : ℝ => log (1+a/u)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)).log (by norm_num)
  have h := ((hr.add (tendsto_mul_log_one_add_div_atTop a)).add
    (hl.const_mul (a-1/2))).sub_const a
  simp only [zero_add, mul_zero, add_zero, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0)] with u hu hv
  change 0 < u+a at hv
  have he : 1+a/u = (u+a)/u := by field
  simp only [err, remLog, log_rec hv, he, log_div hv.ne' hu.ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) pi_pos.ne', log_sqrt pi_pos.le]
  ring

private lemma shifts_sum (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ range m, (j : ℝ)/m = ((m : ℝ)-1)/2 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (sum_range_id_mul_two m)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one, Nat.cast_two,
    Nat.cast_sum] at he
  rw [← Finset.sum_div]
  field_simp
  linarith

private lemma sum_model (m : ℕ) (hm : 1 ≤ m) (u : ℝ) :
    (∑ j ∈ range m, ((u+(j : ℝ)/m-1/2)*log u - u + log (2*π)/2)) =
      (m*u-1/2)*log u - m*u + m*(log (2*π)/2) := by
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_sub_distrib,
    sum_add_distrib, shifts_sum m hm]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

theorem multiplicationConstant : Specs.multiplicationConstant := by
  intro m hm
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht : Tendsto (fun x : ℝ => x/m) atTop atTop := tendsto_id.atTop_div_const hp
  have hs := tendsto_finsetSum (f := fun j : ℕ => fun x : ℝ => err (j/m) (x/m))
    (a := fun _ => (0 : ℝ)) (range m) (fun j _ => (shift (j/m)).comp ht)
  let c := (2*π) ^ (((m : ℝ)-1)/2) * √(m : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have h := (Real.continuous_exp.tendsto _).comp ((hs.sub (shift 0)).add_const (log c))
  simp only [Function.comp_def, sum_const_zero, sub_zero, zero_add, exp_log hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hg (j : ℕ) : 0 < Gamma ((x+j)/m) := Gamma_pos_of_pos (by positivity)
  have hprod := prod_pos (s := range m) (fun j _ => hg j)
  have gx := Gamma_pos_of_pos hx
  apply log_injOn_pos (exp_pos _) (by rw [Set.mem_Ioi]; positivity)
  rw [log_exp, log_div (by positivity) gx.ne', log_mul (by positivity) hprod.ne',
    log_rpow hp, log_prod (fun j _ => (hg j).ne')]
  dsimp only [err, c]
  rw [sum_sub_distrib, sum_model m hm, log_mul (by positivity) (Real.sqrt_pos.2 hp).ne',
    log_rpow (by positivity), log_sqrt hp.le, log_div hx.ne' hp.ne',
    show (m : ℝ) * (x / m) = x by field]
  simp only [add_div, add_zero]
  ring

end JointExpansions.AN14
