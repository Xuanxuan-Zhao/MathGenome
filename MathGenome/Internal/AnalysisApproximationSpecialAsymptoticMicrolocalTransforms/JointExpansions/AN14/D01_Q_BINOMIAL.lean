import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D01_BASIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_Q_BINOMIAL
import Mathlib.Analysis.Analytic.Uniqueness

open Filter Topology
namespace JointExpansions.AN14
noncomputable section
variable {q z : ℂ}

private def coeff (q a : ℂ) (n : ℕ) := qProd a q n / qProd q q n
private def series (q a z : ℂ) := ∑' n, coeff q a n * z^n

private lemma small (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (n : ℕ) :
    ‖z * q^n‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le)) hz

private lemma factor (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (n : ℕ) :
    1 - z * q^n ≠ 0 := by
  intro h
  have hl := small hq hz n
  rw [← sub_eq_zero.mp h, norm_one] at hl
  exact lt_irrefl _ hl

private lemma sums (hq : ‖q‖ < 1) (a : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n => coeff q a n * z^n) := by
  have lim (x : ℂ) : Tendsto (qProd x q) atTop (𝓝 (qProdInf x q)) :=
    (qProd_converges hq).tendsto_at (Set.mem_univ x)
  obtain ⟨C,hC⟩ := ((lim a).div (lim q) (qProdInf_ne_zero hq (factor hq hq))).norm.bddAbove_range
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C) ?_
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self n)) (by positivity)

private lemma recurrence (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    coeff q a (n+1) * (1 - q^(n+1)) = coeff q a n * (1 - a*q^n) := by
  have hf := factor hq hq n
  have step (x : ℂ) : qProd x q (n+1) = qProd x q n * (1-x*q^n) :=
    Finset.prod_range_succ _ _
  unfold coeff
  rw [step, step, pow_succ']
  rw [← div_div, div_mul_cancel₀ _ hf, div_mul_eq_mul_div]

private lemma shift (hq : ‖q‖ < 1) (a : ℂ) (hz : ‖z‖ < 1) :
    (1-z)*series q a z = (1-a*z)*series q a (z*q) := by
  have h := sums hq a hz
  have h' := sums hq a (show ‖z*q‖ < 1 by simpa using small hq hz 1)
  have he : series q a z - series q a (z*q) =
      z * (series q a z - a * series q a (z*q)) := by
    unfold series
    rw [← h.tsum_sub h', (h.sub h').tsum_eq_zero_add]
    simp only [pow_zero, sub_self, zero_add]
    rw [← h'.tsum_mul_left, ← h.tsum_sub (h'.mul_left a), ← (h.sub (h'.mul_left a)).tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [mul_pow]
    calc
      _ = coeff q a (n+1) * (1-q^(n+1)) * z^(n+1) := by ring
      _ = _ := by rw [recurrence hq]; ring
  linear_combination he

private lemma atZero (hq : ‖q‖ < 1) (a : ℂ) :
    Tendsto (series q a) (𝓝 0) (𝓝 1) := by
  have ho : IsOpen {w : ℂ | ‖w‖ < 1/2} := isOpen_lt continuous_norm continuous_const
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n w => coeff q a n * w^n)
    (sums hq a (z := 1/2) (by norm_num)).norm (by intro n; fun_prop) ho
    (by
      intro n w hw
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply pow_le_pow_left₀ (norm_nonneg _)
      norm_num
      exact le_of_lt hw)
  have hc : ContinuousAt (series q a) 0 :=
    (hd.differentiableAt (ho.mem_nhds (show (0:ℂ) ∈ {w : ℂ | ‖w‖ < 1/2} by simp))).continuousAt
  have he : series q a 0 = 1 := by
    unfold series
    rw [tsum_eq_single 0 (by intro n hn; simp [zero_pow hn])]
    simp [coeff, qProd, Specs.qProd]
  simpa only [he] using hc.tendsto

theorem qBinomial : Specs.qBinomial := by
  intro q _ hq a z hz
  let F := fun w => series q a w * qProdInf w q
  have step (w : ℂ) (hw : ‖w‖ < 1) : F w = (1-a*w)*F (w*q) := by
    unfold F
    rw [qProdInf_shift w hq, mul_comm q w, ← mul_assoc, mul_comm (series q a w),
      shift hq a hw, mul_assoc]
  have iter (n : ℕ) : F z = qProd (a*z) q n * F (z*q^n) := by
    induction n with
    | zero => simp [qProd, Specs.qProd]
    | succ n ih =>
      have hp : qProd (a*z) q (n+1) = qProd (a*z) q n * (1-a*z*q^n) :=
        Finset.prod_range_succ _ _
      rw [ih, step _ (small hq hz n), hp, pow_succ, ← mul_assoc z, mul_assoc a z, mul_assoc (qProd _ _ _)]
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul z
  rw [mul_zero] at ht
  have hp : Tendsto (qProd (a*z) q) atTop (𝓝 (qProdInf (a*z) q)) :=
    (qProd_converges hq).tendsto_at (Set.mem_univ _)
  have h0 : qProdInf 0 q = 1 := by simp [qProdInf, Specs.qProdInf]
  have hl : Tendsto (fun n => qProd (a*z) q n * F (z*q^n)) atTop
      (𝓝 (qProdInf (a*z) q * (1 * qProdInf 0 q))) :=
    hp.mul (((atZero hq a).comp ht).mul (((qProdInf_entire hq).continuous.tendsto 0).comp ht))
  simp only [h0, mul_one, ← iter] at hl
  have he : F z = qProdInf (a*z) q := tendsto_nhds_unique tendsto_const_nhds hl
  have eq : series q a z = qProdInf (a*z) q / qProdInf z q :=
    (eq_div_iff (qProdInf_ne_zero hq (factor hq hz))).mpr he
  change HasSum (fun n => coeff q a n * z^n) (qProdInf (a*z) q / qProdInf z q)
  rw [← eq]
  exact (sums hq a hz).hasSum

private lemma telescope (h0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) (z : ℂ) :
    qProdInf ((q^m)⁻¹*z) q =
    (∏ k ∈ Finset.range m, (1-z*(q^(k+1))⁻¹)) * qProdInf z q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : q * ((q^(m+1))⁻¹*z) = (q^m)⁻¹*z := by
      rw [pow_succ, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    rw [qProdInf_shift _ hq, he, ih, Finset.prod_range_succ]
    ring

theorem qBinomialFinite : Specs.qBinomialFinite := by
  intro q h0 hq m z
  have nq := norm_pos_iff.mp h0
  let f := fun w : ℂ => ∑ n ∈ Finset.range (m+1), coeff q (q^m)⁻¹ n * w^n
  let g := fun w : ℂ => ∏ k ∈ Finset.range m, (1-w*(q^(k+1))⁻¹)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have he : f =ᶠ[𝓝 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1 by norm_num)] with w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hs : HasSum (fun n => coeff q (q^m)⁻¹ n * w^n) (f w) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      rw [Finset.mem_range] at hn
      have hp : qProd (q^m)⁻¹ q n = 0 := by
        unfold qProd Specs.qProd
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (show m < n by omega))
          (by rw [inv_mul_cancel₀ (pow_ne_zero m nq), sub_self])
      simp [coeff, hp]
    have hu : f w = qProdInf ((q^m)⁻¹*w) q / qProdInf w q :=
      hs.unique (qBinomial h0 hq _ w hw')
    rw [hu, telescope nq hq, mul_div_cancel_right₀ _ (qProdInf_ne_zero hq (factor hq hw'))]
  exact congrFun ((hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) he) z

end
end JointExpansions.AN14
