import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.KummerSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SeriesData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_REFLECTION
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall

noncomputable section
open Complex MeasureTheory Filter Set Metric
open scoped Topology
namespace JointExpansions.AN14
namespace KummerSeries
abbrev kummerM := AN14.kummerM
abbrev regularizedKummerM := AN14.regularizedKummerM
abbrev kummerOperator := AN14.kummerOperator
end KummerSeries

private lemma rise_succ (a : ℂ) (n : ℕ) :
    rising a (n+1) = rising a n * (a+n) := by
  simp [rising_eq_prod, Finset.prod_range_succ]

private lemma rise_ne {b : ℂ} (hb : allowed b) (n : ℕ) : rising b n ≠ 0 := by
  rw [rising_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => mt eq_neg_of_add_eq_zero_left (hb j)

private lemma gamma_shift {b : ℂ} (hb : allowed b) (n : ℕ) :
    Gamma (b+n) = rising b n * Gamma b :=
  (div_eq_iff (Gamma_ne_zero hb)).mp (Gamma_add_nat_div_Gamma_eq b hb)

private lemma term_eq (a b z : ℂ) (hb : allowed b) (n : ℕ) :
    regularizedKummerTerm n (a,b,z) = kummerCoeff a b n * z^n / Gamma b := by
  simp only [regularizedKummerTerm, kummerCoeff, gamma_shift hb, div_eq_mul_inv, mul_inv]
  ring

theorem kummer_regularized_eq : Specs.kummer_regularized_eq := by
  intro a b z hb
  unfold regularizedKummerM kummerM
  simp_rw [term_eq a b z hb, tsum_div_const]

private lemma term_diff (n : ℕ) : Differentiable ℂ (regularizedKummerTerm n) := by
  have h : Differentiable ℂ (fun p : ℂ × ℂ × ℂ => rising p.1 n) := by
    induction n with
    | zero => simp [rising]
    | succ n ih => simp_rw [rise_succ]; exact ih.mul (by fun_prop)
  unfold regularizedKummerTerm
  simp only [div_eq_mul_inv, mul_inv]
  exact (h.mul ((differentiable_one_div_Gamma.comp
    (show Differentiable ℂ (fun p : ℂ × ℂ × ℂ => p.2.1 + n) by fun_prop)).mul
    (differentiable_const _))).mul (by fun_prop)

private lemma ratio_bound (p : ℂ × ℂ × ℂ) (n : ℕ) (hn : 8 * ‖p‖ + 1 ≤ (n : ℝ)) :
    ‖regularizedKummerTerm (n+1) p‖ ≤ 1/2 * ‖regularizedKummerTerm n p‖ := by
  have ha := norm_fst_le p
  have hb := (norm_fst_le p.2).trans (norm_snd_le p)
  have hz := (norm_snd_le p.2).trans (norm_snd_le p)
  have hl := norm_sub_le (p.2.1 + (n : ℂ)) p.2.1
  rw [add_sub_cancel_left, Complex.norm_natCast] at hl
  have hu := norm_add_le p.1 (n : ℂ)
  rw [Complex.norm_natCast] at hu
  have hp : 0 < ‖p.2.1 + (n : ℂ)‖ := by linarith [norm_nonneg p]
  have hq : ‖(p.1+n)*p.2.2 / ((p.2.1+n)*((n:ℂ)+1))‖ ≤ 1/2 := by
    rw [norm_div, norm_mul, norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    apply (div_le_iff₀ (by positivity)).2
    have h1 : ‖p.1+(n:ℂ)‖ ≤ 2 * ‖p.2.1+(n:ℂ)‖ := by linarith [norm_nonneg p]
    have h2 : ‖p.2.2‖ ≤ ((n:ℝ)+1)/4 := by linarith [norm_nonneg p]
    nlinarith [mul_le_mul h1 h2 (norm_nonneg _) (by positivity)]
  have he : regularizedKummerTerm (n+1) p =
      (p.1+n)*p.2.2 / ((p.2.1+n)*((n:ℂ)+1)) * regularizedKummerTerm n p := by
    simp only [regularizedKummerTerm, rise_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, ← add_assoc, Gamma_add_one _ (norm_pos_iff.mp hp), pow_succ,
      div_eq_mul_inv, mul_inv]
    ring
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

theorem kummer_regularized_normal : Specs.kummer_regularized_normal := by
  intro K hK
  let := isCompact_iff_compactSpace.mp hK
  let f : ℕ → C(K, ℂ) := fun n => ⟨_, (term_diff n).continuous.comp continuous_subtype_val⟩
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have hs : Summable (fun n => ‖f n‖) := by
    apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*R+1))]
      with n hn
    simp only [norm_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro p
    have hp : ‖p.val‖ ≤ R := hR _ p.property
    exact (ratio_bound p.val n (by change 8*R+1 ≤ (n:ℝ) at hn; linarith)).trans
      (mul_le_mul_of_nonneg_left ((f n).norm_coe_le_norm p) (by positivity))
  exact ⟨_,hs, fun n p hp => (f n).norm_coe_le_norm ⟨p,hp⟩⟩

theorem kummer_normal : Specs.kummer_normal := by
  intro K hK hb
  obtain ⟨u,hu,h⟩ := kummer_regularized_normal K hK
  have hc : ContinuousOn (fun p : ℂ × ℂ × ℂ => Gamma p.2.1) K := by
    intro p hp
    exact ((differentiableAt_Gamma _ (hb p hp)).continuousAt.comp (f := fun q : ℂ × ℂ × ℂ => q.2.1)
      (continuous_fst.comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨_,hu.mul_right R, fun n p hp => ?_⟩
  have he := term_eq p.1 p.2.1 p.2.2 (hb p hp) n
  rw [← (eq_div_iff (Gamma_ne_zero (hb p hp))).mp he, norm_mul]
  exact mul_le_mul (h n p hp) (hR p hp) (norm_nonneg _) ((norm_nonneg _).trans (h n p hp))

theorem kummer_regularized_entire : Specs.kummer_regularized_entire := by
  intro p
  obtain ⟨u,hu,h⟩ := kummer_regularized_normal _ (isCompact_closedBall p 2)
  have hp : p ∈ ball p 1 := mem_ball_self (by norm_num)
  have hk : ∀ x ∈ ball p 1, x ∈ closedBall p 2 :=
    fun _ hx => (mem_ball.mp hx).le.trans (by norm_num)
  refine (hasFDerivAt_tsum_of_isPreconnected (hu.add hu) isOpen_ball
    (convex_ball p 1).isPreconnected (fun n x _ => (term_diff n x).hasFDerivAt)
    ?_ hp (hu.of_norm_bounded (fun n => h n p (hk p hp))) hp).differentiableAt
  intro n x hx
  apply le_trans (Complex.norm_fderiv_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := u n + u n)
    (term_diff n).differentiableOn ?_ (by norm_num))
  · simp
  intro y hy
  apply mem_closedBall.mpr
  rw [dist_eq_norm_sub]
  have hy' : y ∈ closedBall p 2 := mem_closedBall.mpr (by
    linarith [dist_triangle y x p, mem_ball.mp hy, mem_ball.mp hx])
  exact (norm_sub_le _ _).trans (add_le_add (h n y hy') (h n x (hk x hx)))

private lemma m_diff (a b : ℂ) (hb : allowed b) : Differentiable ℂ (kummerM a b) := by
  have he : kummerM a b = fun z => regularizedKummerM a b z * Gamma b :=
    funext fun z => ((eq_div_iff (Gamma_ne_zero hb)).mp (kummer_regularized_eq a b z hb)).symm
  rw [he]
  exact (Differentiable.comp (show Differentiable ℂ
    (fun p : ℂ × ℂ × ℂ => regularizedKummerM p.1 p.2.1 p.2.2) from kummer_regularized_entire)
    (show Differentiable ℂ (fun z : ℂ => (a,b,z)) by fun_prop)).mul_const _

private lemma m_jet (a b : ℂ) (hb : allowed b) (n : ℕ) :
    iteratedDeriv n (kummerM a b) 0 = rising a n / rising b n := by
  let p := FormalMultilinearSeries.ofScalars ℂ (kummerCoeff a b)
  have hr : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    obtain ⟨u,hu,h⟩ := kummer_normal {(a,b,((r:ℝ):ℂ))} (isCompact_singleton)
      (by rintro _ rfl; exact hb)
    apply hu.of_nonneg_of_le (fun _ => by positivity)
    intro m
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      h m (a,b,((r:ℝ):ℂ)) (mem_singleton _)
  have he : kummerM a b = p.sum := by
    ext1 z
    simp [kummerM, p, FormalMultilinearSeries.sum, mul_comm]
  rw [he, iteratedDeriv_eq_iteratedFDeriv,
    ← (p.hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.zero_lt_top)).factorial_smul 1]
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, kummerCoeff]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [rise_ne hb n]

private lemma germ_eq {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) : f =ᶠ[𝓝 0] g := by
  have hs := hf.hasFPowerSeriesAt.eventually_hasSum_sub
  simp_rw [h] at hs
  filter_upwards [hs,hg.hasFPowerSeriesAt.eventually_hasSum_sub] with z hz hz' using hz.unique hz'

private lemma op_diff (a b : ℂ) {y : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ y z) :
    deriv (kummerOperator a b y) z = kummerOperator (a+1) (b+1) (deriv y) z := by
  have h₁ := h.differentiableAt.hasDerivAt
  have h₂ := h.deriv.differentiableAt.hasDerivAt
  have h₃ := h.deriv.deriv.differentiableAt.hasDerivAt
  have hd := ((((hasDerivAt_id' z).mul h₃).add
    (((hasDerivAt_const z b).sub (hasDerivAt_id' z)).mul h₂)).sub (h₁.const_mul a)).deriv
  unfold kummerOperator
  refine hd.trans ?_
  simp only [Pi.sub_apply]
  ring

private lemma op_jet (a b : ℂ) {y : ℂ → ℂ} (h : AnalyticAt ℂ y 0) (n : ℕ) :
    iteratedDeriv n (kummerOperator a b y) 0 =
    (b+n) * iteratedDeriv (n+1) y 0 - (a+n) * iteratedDeriv n y 0 := by
  induction n generalizing a b y with
  | zero => simp [kummerOperator, iteratedDeriv_succ']
  | succ n ih =>
    have he : deriv (kummerOperator a b y) =ᶠ[𝓝 0] kummerOperator (a+1) (b+1) (deriv y) :=
      h.eventually_analyticAt.mono fun _ hz => op_diff a b hz
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq, ih _ _ h.deriv,
      iteratedDeriv_succ' (n := n+1) (f := y), iteratedDeriv_succ' (n := n) (f := y), Nat.cast_succ]
    ring

private lemma shift_ne {b : ℂ} (hb : allowed b) (n : ℕ) : b+n ≠ 0 :=
  mt eq_neg_of_add_eq_zero_left (hb n)

theorem kummer_solution : Specs.kummer_solution := by
  intro a b hb
  have hm := m_diff a b hb
  refine ⟨hm, by simpa [rising] using m_jet a b hb 0, ?_⟩
  have hop : AnalyticOnNhd ℂ (kummerOperator a b (kummerM a b)) univ := by
    intro z _
    have h := hm.analyticAt z
    exact ((analyticAt_id.mul h.deriv.deriv).add
      ((analyticAt_const.sub analyticAt_id).mul h.deriv)).sub (analyticAt_const.mul h)
  have he : kummerOperator a b (kummerM a b) =ᶠ[𝓝 0] fun _ => 0 := by
    apply germ_eq (hop _ (mem_univ _)) analyticAt_const
    intro n
    rw [op_jet a b (hm.analyticAt 0), m_jet a b hb, m_jet a b hb,
      rise_succ, rise_succ, iteratedDeriv_const, ite_self]
    field_simp [rise_ne hb n, shift_ne hb n]
    <;> ring
  exact fun z => congrFun (hop.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he) z

theorem kummer_unique : Specs.kummer_unique := by
  intro a b hb y hy hy0 he
  have hm := kummer_solution a b hb
  apply germ_eq hy (hm.1.analyticAt 0)
  intro n
  induction n with
  | zero => simpa using hy0.trans hm.2.1.symm
  | succ n ih =>
    have eq : kummerOperator a b y =ᶠ[𝓝 0] kummerOperator a b (kummerM a b) :=
      he.mono fun z hz => hz.trans (hm.2.2 z).symm
    have hj := eq.iteratedDeriv_eq n
    rw [op_jet a b hy, op_jet a b (hm.1.analyticAt 0), ih] at hj
    exact mul_left_cancel₀ (shift_ne hb n) (sub_left_inj.mp hj)

private lemma exp_integral (z : ℂ) (w : ℝ → ℂ) (hw : IntervalIntegrable w volume 0 1) :
    HasSum (fun n : ℕ => ∫ t in (0:ℝ)..1, (z * t)^n / n.factorial * w t)
      (∫ t in (0:ℝ)..1, exp (z*t) * w t) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp z).summable.norm
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℕ) (t : ℝ) => (z * t)^n / n.factorial * w t)
    (f := fun t : ℝ => exp (z*t) * w t)
    (fun n t => ‖z ^ n / n.factorial‖ * ‖w t‖) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (intervalIntegrable_iff.mp (hw.continuousOn_mul
      (g := fun t : ℝ => (z*t)^n / n.factorial) (by fun_prop))).aestronglyMeasurable
  · intro n
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    rw [norm_mul, mul_pow, mul_div_right_comm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)) (norm_nonneg _)
  · exact Eventually.of_forall fun t _ => hs.mul_right _
  · simp_rw [tsum_mul_right]
    exact hw.norm.const_mul _
  · filter_upwards with t _
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (z*t)).mul_right _

private lemma pos_allowed {a : ℂ} (ha : 0 < a.re) : allowed a := by
  intro k he
  rw [he, neg_re, natCast_re] at ha
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg k))) ha

theorem kummer_euler : Specs.kummer_euler := by
  intro a b z ha hab
  have hb := ha.trans hab
  have hd : 0 < (b-a).re := by rw [sub_re]; linarith
  let w := fun t : ℝ => (t:ℂ) ^ (a-1) * (1-(t:ℂ)) ^ (b-a-1)
  have hw : IntervalIntegrable w volume 0 1 := (beta_integral a (b-a) ha hd).1
  refine ⟨hw.continuousOn_mul (by fun_prop), ?_⟩
  change kummerM a b z = _ * ∫ t in (0:ℝ)..1, exp (z*t) * w t
  rw [← (exp_integral z w hw).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : (∫ t in (0:ℝ)..1, (z*t)^n / n.factorial * w t) =
      z^n / n.factorial * betaIntegral (a+n) (b-a) := by
    unfold betaIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    dsimp [w]
    rw [show a + (n:ℂ) - 1 = (a-1) + n by ring, cpow_add _ _ ht', cpow_natCast, mul_pow]
    ring
  have han : 0 < (a+n).re := by simp only [add_re, natCast_re]; positivity
  rw [he, betaIntegral_eq_Gamma_mul_div _ _ han hd,
    show a + (n:ℂ) + (b-a) = b+n by ring, gamma_shift (pos_allowed ha),
    gamma_shift (pos_allowed hb)]
  unfold kummerCoeff
  field_simp [Gamma_ne_zero_of_re_pos ha, Gamma_ne_zero_of_re_pos hb,
    Gamma_ne_zero_of_re_pos hd, rise_ne (pos_allowed hb) n]
  <;> ring

end JointExpansions.AN14
