import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_08
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Real Filter Topology
open scoped ContDiff
namespace FourVolumes.EQ01.C03_08
open PeriodicUniqueness

private theorem wave (n : ℕ) (a : ℝ) :
    Slice (fun x => a * sin (n * x)) (fun x => (n : ℝ)^2 * (a * sin (n * x))) := by
  refine ⟨fun x => ?_, fun x => a * (cos (n * x) * n), fun x => ?_, fun x => ?_⟩
  · simp only [mul_add, sin_add_nat_mul_two_pi]
  · simpa using (((hasDerivAt_id' x).const_mul (n : ℝ)).sin.const_mul a)
  · convert ((((hasDerivAt_id' x).const_mul (n : ℝ)).cos.mul_const n).const_mul a) using 1
    ring

private theorem bound (j n : ℕ) (a b x : ℝ) :
    |iteratedDeriv j (fun y : ℝ => a * sin (n * y + b)) x| ≤ (n : ℝ)^j * |a| := by
  induction j generalizing a b with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  | succ j ih =>
    have e : deriv (fun y : ℝ => a * sin (n * y + b)) =
        fun y => a * n * sin (n * y + (b + π / 2)) := by
      funext y
      rw [((((hasDerivAt_id' y).const_mul (n : ℝ)).add_const b).sin.const_mul a).deriv,
        ← add_assoc, sin_add_pi_div_two]
      ring
    rw [iteratedDeriv_succ', e]
    refine (ih _ _).trans (le_of_eq ?_)
    rw [abs_mul, Nat.abs_cast, pow_succ]
    ring

private theorem small (a : ℕ → ℝ)
    (ha : ∀ j : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^j * |a n|) atTop (𝓝 0)) :
    DataLimit (fun n x => a n * sin (n * x)) := by
  intro k ε hε
  apply (eventually_all_finite (Set.finite_Iic k)).mpr
  intro j _
  filter_upwards [(ha j).eventually (gt_mem_nhds hε)] with n hn x
  simpa only [add_zero] using (bound j n (a n) 0 x).trans_lt hn

private theorem analyticH (n : ℕ) (p : ℝ × ℝ) : AnalyticAt ℝ (harmonic n).uncurry p := by
  apply ContDiffAt.analyticAt
  unfold Function.uncurry harmonic
  simp only [div_eq_mul_inv]
  fun_prop

private theorem analyticV (n : ℕ) (p : ℝ × ℝ) : AnalyticAt ℝ (backward n).uncurry p := by
  apply ContDiffAt.analyticAt
  unfold Function.uncurry backward
  fun_prop

private theorem rootTop : Tendsto (fun n : ℕ => √n) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem peak {n : ℕ} (hn : 0 < (n : ℝ)) :
    sin (n * (π / 2 / n)) = 1 := by
  rw [mul_div_cancel₀ _ hn.ne', sin_pi_div_two]

private theorem growH : Diverges harmonic := by
  intro t ht M
  have lim := (tendsto_exp_div_pow_atTop 2).comp rootTop
  filter_upwards [lim.eventually (eventually_gt_atTop (2*M+1)),
    rootTop.eventually (eventually_ge_atTop (2/t)), eventually_ge_atTop 1] with n he hr hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  change 2*M+1 < exp (√n) / (√n)^2 at he
  rw [sq_sqrt hp.le, lt_div_iff₀ hp] at he
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hr) (sqrt_nonneg (n : ℝ))
  change √n * 2 ≤ √n * (√n * t) at h
  rw [← mul_assoc, mul_self_sqrt hp.le] at h
  have hbig : exp (√n) ≤ exp (-√n) * exp (n*t) := by
    rw [← exp_add, exp_le_exp]
    linarith
  have hsmall : exp (-√n) * exp (-(n*t)) ≤ 1 := by
    rw [← exp_add, exp_le_one_iff]
    linarith [sqrt_nonneg (n : ℝ), mul_pos hp ht]
  refine ⟨π / 2 / n, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  rw [harmonic, peak hp, mul_one, lt_div_iff₀ hp, sinh_eq]
  linarith

private theorem growV : Diverges backward := by
  intro t ht M
  have lim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop (2/t)),
    lim.eventually (eventually_gt_atTop M), lim.eventually (eventually_gt_atTop 0)] with n hr hm hp
  refine ⟨π / 2 / n, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  rw [backward, peak hp, mul_one]
  have h : 2 ≤ (n : ℝ) * t := (div_le_iff₀ ht).mp hr
  change M < (n : ℝ) at hm
  linarith [mul_le_mul_of_nonneg_left h hp.le, add_one_le_exp ((n : ℝ)^2 * t - n)]

private theorem unstable {f g : ℕ → ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hf : DataLimit f) (hg : DataLimit g) (hu : Diverges u) : Unstable f g u := by
  rintro t ht ⟨k, δ, hδ, h⟩
  obtain ⟨n, hn, hf', hg', x, hx⟩ :=
    ((eventually_gt_atTop 0).and ((hf k δ hδ).and
      ((hg k δ hδ).and (hu t ht 1)))).exists
  exact hx.not_ge (h n hn hf' hg' x)

theorem instability : Spec.instability := by
  suffices data : DataLimit (fun n => harmonic n 0) ∧ DataLimit (fun n => slope n 0) ∧
      DataLimit (fun n => backward n 0) by
    obtain ⟨h, s, v⟩ := data
    refine ⟨?_, h, s, v, growH, growV, unstable h s growH, unstable v v growV⟩
    intro n hn
    have hp : (n : ℝ) ≠ 0 := by positivity
    refine ⟨analyticH n, analyticV n, fun x => by simp [harmonic], ?_, ?_,
      fun t => wave n _, ?_, fun t => wave n _⟩
    · intro t x
      unfold harmonic slope
      convert (((((hasDerivAt_id' t).const_mul (n : ℝ)).sinh.const_mul
        (exp (-√n))).div_const n).mul_const (sin (n*x))) using 1
      field_simp
    · intro t x
      unfold harmonic slope
      convert ((((hasDerivAt_id' t).const_mul (n : ℝ)).cosh.const_mul
        (exp (-√n))).mul_const (sin (n*x))) using 1
      field_simp
    · intro t x
      unfold backward
      convert ((((hasDerivAt_id' t).const_mul ((n : ℝ)^2)).sub_const (n : ℝ)).exp.mul_const
        (sin (n*x))) using 1
      ring
  refine ⟨?_, ?_, ?_⟩
  · unfold harmonic
    simpa using small (fun _ => 0) (fun j => by simp)
  · unfold slope
    simp only [mul_zero, cosh_zero, mul_one]
    apply small
    intro j
    refine ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*j)).comp rootTop).congr ?_
    intro n
    simp [pow_mul, sq_sqrt, abs_of_pos (exp_pos _)]
  · unfold backward
    simp only [mul_zero, zero_sub]
    apply small
    intro j
    simpa [Function.comp_def, abs_of_pos (exp_pos _)] using
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))

end FourVolumes.EQ01.C03_08
