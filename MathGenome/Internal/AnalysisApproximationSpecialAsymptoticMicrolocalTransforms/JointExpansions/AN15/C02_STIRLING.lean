import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_STIRLING
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Real Filter Topology Stirling Real.BohrMollerup
namespace JointExpansions.AN15

private noncomputable def remLog (x : ℝ) :=
  log (Gamma (x+1)) - (x + 1/2) * log x + x - 1/2 * log 2 - log (√π)

private lemma log_rec {x : ℝ} (hx : 0 < x) :
    log (Gamma (x+1)) = log (Gamma x) + log x := by
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]

private lemma rem_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => remLog (x+n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have h₂ := (tendsto_mul_log_one_add_div_atTop x).comp hn
  have h₃ : Tendsto (fun n : ℕ => log (1 + x / (n : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := x)).div_atTop hn)).log (by norm_num)
  have h := (((h₁.sub_const (log (√π))).add
    ((tendsto_const_nhds (x := log (Gamma x))).sub (tendsto_log_gamma hx))).add
    ((tendsto_const_nhds (x := x)).sub h₂)).sub (h₃.const_mul (x+1/2))
  simp only [sub_self, add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have he := f_add_nat_eq (f := fun y => log (Gamma y)) (fun hy => log_rec hy) hx (n+1)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at he
  have he' : 1 + x / n = (x + n) / n := by field
  simp only [Function.comp_apply, remLog, he, logGammaSeq, log_stirlingSeq_formula, he']
  simp (disch := positivity) only [log_div, log_mul, log_exp]
  ring

private lemma step_bounds {x : ℝ} (hx : 0 < x) :
    1 / (12 * (x+1)) - 1 / (12 * (x+1+1)) ≤ remLog x - remLog (x+1) ∧
    remLog x - remLog (x+1) ≤ 1 / (12*x) - 1 / (12*(x+1)) := by
  let r := (1 / (2*x+1))^2
  have hr : 0 < r := by unfold r; positivity
  have hlt : r < 1 := pow_lt_one₀ (by positivity) (by rw [div_lt_iff₀ (by positivity)]; linarith) (by decide)
  let f (k : ℕ) := (1 : ℝ) / (2*k+1) * r^k
  have hs : HasSum (fun k => f (k+1)) (remLog x - remLog (x+1)) := by
    rw [hasSum_nat_add_iff]
    convert (hasSum_log_one_add_inv hx).mul_left (x + 1/2) using 1
    · ext k
      dsimp only [f,r]
      rw [← pow_mul, pow_add]
      field
    · have he : 1 + x⁻¹ = (x+1)/x := by field
      simp only [remLog, log_rec (show 0 < x+1 by positivity), he,
        log_div (by positivity : x+1 ≠ 0) hx.ne', Finset.range_one, Finset.sum_singleton, f,
        Nat.cast_zero, mul_zero, zero_add, div_one, pow_zero, mul_one]
      ring
  constructor
  · have h := hs.summable.le_tsum 0 (fun k _ => by dsimp [f]; positivity)
    rw [hs.tsum_eq, zero_add] at h
    refine le_trans ?_ h
    norm_num [f,r]
    field_simp
    nlinarith
  · have hg := ((hasSum_geometric_of_lt_one hr.le hlt).mul_right r).div_const 3
    refine le_trans (hasSum_le (fun j => ?_) hs hg) ?_
    · simp only [f, Nat.cast_add, Nat.cast_one, pow_succ]
      rw [div_eq_mul_one_div _ 3, mul_comm (r ^ j * r)]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])) (by positivity)
    · rw [inv_eq_one_div]
      have hpos := sub_pos.mpr hlt
      field_simp
      dsimp [r]
      field_simp
      linarith

private lemma rem_bounds {x : ℝ} (hx : 0 < x) :
    1 / (12 * (x+1)) ≤ remLog x ∧ remLog x ≤ 1 / (12*x) := by
  have hn : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 1 / (12 * (x+n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hn.const_mul_atTop (by norm_num))
  have hu : Tendsto (fun n : ℕ => 1 / (12 * (x+n+1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ _ hn).const_mul_atTop (by norm_num))
  have hb (n : ℕ) :
      1 / (12*(x+1)) - remLog x ≤ 1 / (12*(x+n+1)) - remLog (x+n) ∧
      remLog x - 1 / (12*x) ≤ remLog (x+n) - 1 / (12*(x+n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      obtain ⟨h₁,h₂⟩ := step_bounds (show 0 < x + n by positivity)
      constructor <;> linarith [ih.1, ih.2]
  have hl := ge_of_tendsto (hu.sub (rem_limit hx)) (Eventually.of_forall fun n => (hb n).1)
  have hr := ge_of_tendsto ((rem_limit hx).sub ht) (Eventually.of_forall fun n => (hb n).2)
  constructor <;> linarith

private lemma gamma_factor {x : ℝ} (hx : 0 < x) :
    Gamma (x+1) = √(2 * π * x) * (x / exp 1) ^ x * exp (remLog x) := by
  apply log_injOn_pos (Gamma_pos_of_pos (by positivity)) (by rw [Set.mem_Ioi]; positivity)
  rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_sqrt (by positivity)]
  simp (disch := positivity) only [log_mul, log_div, log_exp, remLog, log_sqrt]
  ring

theorem stirlingFirstCorrection : Specs.JointExpansions.AN15.stirlingFirstCorrection := by
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hp : 0 < x := by linarith
  obtain ⟨hl,hu⟩ := rem_bounds hp
  have hn : 0 ≤ remLog x := le_trans (by positivity) hl
  have hs : remLog x ≤ 1 / x :=
    hu.trans (one_div_le_one_div_of_le hp (by linarith))
  have he := abs_exp_sub_one_sub_id_le (x := remLog x)
    (by rw [abs_of_nonneg hn]; exact hs.trans ((div_le_iff₀ hp).mpr (by linarith)))
  have he' : |exp (remLog x) - 1 - remLog x| ≤ 1 / x^2 :=
    he.trans (by simpa [div_pow] using pow_le_pow_left₀ hn hs 2)
  have hd : 1 / (12*x) - 1 / x^2 ≤ remLog x := by
    refine le_trans ?_ hl
    field_simp
    linarith
  refine ⟨exp (remLog x) - 1 - 1 / (12*x), ?_, ?_⟩
  · rw [show (2:ℝ) / x^2 = 1 / x^2 + 1 / x^2 by ring]
    obtain ⟨ha,hb⟩ := abs_le.mp he'
    have : 0 < 1 / x^2 := by positivity
    apply abs_le.mpr
    constructor <;> linarith
  · rw [gamma_factor hp]
    ring

end JointExpansions.AN15
