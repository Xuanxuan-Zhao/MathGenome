import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SeriesData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GaussSeries
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Complex Filter Metric Set
open scoped Topology
namespace JointExpansions.AN14

theorem rising_gamma : Specs.rising_gamma :=
  fun a ha _ => (Gamma_add_nat_div_Gamma_eq a ha).symm

theorem rising_terminate : Specs.rising_terminate := by
  intro m n h
  rw [rising_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (neg_add_cancel _)

theorem gauss_terminate : Specs.gauss_terminate := by
  rintro a b c m n (rfl|rfl) h <;>
    simp [gaussCoeff, regGaussCoeff, rising_terminate m n h]

theorem gauss_div_gamma : Specs.gauss_div_gamma :=
  fun _ _ _ _ hc => ordinaryHypergeometric_div_Gamma_eq hc

private lemma rise_next (a : ℂ) (n : ℕ) :
    rising a (n+1) = rising a n * (a+n) := by
  simp [rising_eq_prod, Finset.prod_range_succ]

theorem regGauss_recurrence : Specs.regGauss_recurrence := by
  intro a b c n
  have h : (c + n) * (Gamma (c + n + 1))⁻¹ = (Gamma (c+n))⁻¹ := by
    by_cases e : c + n = 0
    · simp [e]
    rw [Gamma_add_one _ e, mul_inv_rev, mul_comm, mul_assoc, inv_mul_cancel₀ e, mul_one]
  simp only [regGaussCoeff, rise_next, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, ← add_assoc, div_eq_mul_inv, mul_inv_rev]
  rw [add_comm (n : ℂ) c, ← h]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

private lemma ordinary_coeff (a b c : ℂ) (n : ℕ) :
    (ordinaryHypergeometricSeries ℂ a b c).coeff n = gaussCoeff a b c n := by
  rw [ordinaryHypergeometricSeries, FormalMultilinearSeries.coeff_ofScalars]
  simp only [ordinaryHypergeometricCoefficient, gaussCoeff, rising, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma scale_coeff (a b c : ℂ) (hc : allowed c) (n : ℕ) :
    (Gamma c)⁻¹ * gaussCoeff a b c n = regGaussCoeff a b c n := by
  rw [← ordinary_coeff, Gamma_inv_mul_ordinaryHypergeometricSeries_eq hc,
    coeff_regularizedGaussHGFunSeries]
  rfl

theorem gauss_recurrence : Specs.gauss_recurrence := by
  intro a b c hc n
  apply mul_left_cancel₀ (inv_ne_zero (Gamma_ne_zero hc))
  rw [mul_left_comm, scale_coeff _ _ _ hc, regGauss_recurrence a b c n,
    mul_left_comm (Gamma c)⁻¹, scale_coeff _ _ _ hc]

private lemma op_shift (a b c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    deriv (gaussOperator a b c f) =ᶠ[𝓝 0] gaussOperator (a+1) (b+1) (c+1) (deriv f) := by
  filter_upwards [hf.eventually_analyticAt] with z hz
  have d := hasDerivAt_id' z
  have h := (((d.mul ((hasDerivAt_const z (1 : ℂ)).sub d)).mul
    hz.deriv.deriv.differentiableAt.hasDerivAt).add
    (((hasDerivAt_const z c).sub (d.const_mul (a+b+1))).mul
      hz.deriv.differentiableAt.hasDerivAt)).sub
        (hz.differentiableAt.hasDerivAt.const_mul (a*b))
  exact h.deriv.trans (by simp only [gaussOperator, Pi.sub_apply, Pi.mul_apply]; ring)

private lemma op_deriv (a b c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (gaussOperator a b c f) 0 =
      (n+c) * iteratedDeriv (n+1) f 0 - (n+a)*(n+b)*iteratedDeriv n f 0 := by
  induction n generalizing a b c f with
  | zero => simp [gaussOperator, iteratedDeriv_succ']
  | succ n ih =>
    rw [iteratedDeriv_succ', (op_shift a b c hf).iteratedDeriv_eq n, ih _ _ _ hf.deriv,
      iteratedDeriv_succ' (n := n+1) (f := f), iteratedDeriv_succ' (n := n) (f := f),
      Nat.cast_succ]
    ring

private lemma disk_result (a b c : ℂ) (u : ℕ → ℂ) (hu : gaussRec a b c u)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (hp : 1 ≤ p.radius) (he : ∀ n, p.coeff n = u n)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n => u n * z ^ n) (p.sum z) ∧ AnalyticAt ℂ p.sum z ∧
    gaussOperator a b c p.sum z = 0 := by
  have h := p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hp)
  have sub : ball (0 : ℂ) 1 ⊆ eball 0 p.radius := by
    intro w hw
    apply lt_of_lt_of_le _ hp
    rw [edist_dist, ENNReal.ofReal_lt_one]
    exact hw
  have hz' : z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have ha : AnalyticOnNhd ℂ p.sum (ball 0 1) := fun w hw => h.analyticAt_of_mem (sub hw)
  refine ⟨?_, ha z hz', ?_⟩
  · simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, he, smul_eq_mul,
      mul_comm, zero_add] using h.hasSum (sub hz')
  have hd (n : ℕ) : iteratedDeriv n p.sum 0 = (n.factorial : ℂ) * u n := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← h.factorial_smul, nsmul_eq_mul, ← he]
    rfl
  have hop : DifferentiableOn ℂ (gaussOperator a b c p.sum) (ball 0 1) := by
    intro w hw
    have hw' := ha w hw
    unfold gaussOperator
    have d := (hasDerivAt_id' w).differentiableAt
    exact ((((d.mul ((differentiableAt_const (1 : ℂ)).sub d)).mul
      hw'.deriv.deriv.differentiableAt).add (((differentiableAt_const c).sub
      (d.const_mul (a+b+1))).mul hw'.deriv.differentiableAt)).sub
      (hw'.differentiableAt.const_mul (a*b))).differentiableWithinAt
  have heq (n : ℕ) : iteratedDeriv n (gaussOperator a b c p.sum) 0 = 0 := by
    rw [op_deriv _ _ _ (ha 0 (mem_ball_self zero_lt_one)), hd, hd, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    linear_combination (n.factorial : ℂ) * hu n
  simpa [heq] using (Complex.taylorSeries_eq_on_ball hop hz').symm

theorem regGauss_disk : Specs.regGauss_disk := by
  intro a b c z hz
  exact disk_result a b c _ (regGauss_recurrence a b c) _
    (radius_regularizedGaussHGFunSeries_ge_one a b c)
    (fun _ => coeff_regularizedGaussHGFunSeries) z hz

theorem gauss_disk : Specs.gauss_disk := by
  intro a b c z hc hz
  refine disk_result a b c _ (gauss_recurrence a b c hc)
    (ordinaryHypergeometricSeries ℂ a b c) ?_ (ordinary_coeff a b c) z hz
  by_cases ha : allowed a
  · by_cases hb : allowed b
    · apply le_of_eq
      symm
      apply ordinaryHypergeometricSeries_radius_eq_one
      intro n
      exact ⟨fun e => ha n (neg_eq_iff_eq_neg.mp e.symm), fun e => hb n (neg_eq_iff_eq_neg.mp e.symm), fun e => hc n (neg_eq_iff_eq_neg.mp e.symm)⟩
    unfold allowed at hb
    push Not at hb
    obtain ⟨n,rfl⟩ := hb
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact le_top
  unfold allowed at ha
  push Not at ha
  obtain ⟨n,rfl⟩ := ha
  rw [ordinaryHypergeometric_radius_top_of_neg_nat₁]
  exact le_top

theorem gauss_origin : Specs.gauss_origin := by
  intro a b c hc
  have h0 : gaussSeries a b c 0 = 1 := ordinaryHypergeometric_zero a b c
  refine ⟨h0, ?_⟩
  intro y hy hy0 hyop
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (gaussSeries a b c) z ∧
      gaussOperator a b c (gaussSeries a b c) z = 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact (gauss_disk a b c z hc (by simpa using hz)).2
  have recD (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
      (ho : gaussOperator a b c f =ᶠ[𝓝 0] fun _ => 0) (n : ℕ) :
      (n+c) * iteratedDeriv (n+1) f 0 = (n+a)*(n+b)*iteratedDeriv n f 0 := by
    rw [← sub_eq_zero, ← op_deriv _ _ _ hf, ho.iteratedDeriv_eq n]
    simp
  have eq (n : ℕ) : iteratedDeriv n y 0 = iteratedDeriv n (gaussSeries a b c) 0 := by
    induction n with
    | zero => simp [hy0, h0]
    | succ n ih =>
      have hn : (n : ℂ) + c ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left (hc n)
      apply mul_left_cancel₀ hn
      rw [recD _ hy hyop, recD _ hd.self_of_nhds.1 (hd.mono fun _ h => h.2), ih]
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hy.eventually_analyticAt.and hd)
  have h₁ : DifferentiableOn ℂ y (ball 0 r) :=
    fun _ h => (hs h).1.differentiableAt.differentiableWithinAt
  have h₂ : DifferentiableOn ℂ (gaussSeries a b c) (ball 0 r) :=
    fun _ h => (hs h).2.1.differentiableAt.differentiableWithinAt
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  rw [← taylorSeries_eq_on_ball h₁ hz, ← taylorSeries_eq_on_ball h₂ hz]
  simp_rw [eq]

private lemma ratio_bound (K : Set GaussPoint) (hK : IsCompact K) (hne : K.Nonempty)
    (hz : ∀ p ∈ K, ‖p.2.2.2‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ p ∈ K,
      ‖((n : ℂ) + p.1) * (n + p.2.1) * p.2.2.2‖ <
        r * ‖((n : ℂ) + 1) * (n + p.2.2.1)‖ := by
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne
    (show ContinuousOn (fun p : GaussPoint => ‖p.2.2.2‖) K by fun_prop)
  obtain ⟨r,hr,hr1⟩ := exists_between (hz x hx)
  refine ⟨r, (norm_nonneg _).trans hr.le, hr1, ?_⟩
  let U : Set (ℂ × GaussPoint) := {q |
    ‖(1 + q.1 * q.2.1) * (1 + q.1 * q.2.2.1) * q.2.2.2.2‖ <
      r * ‖(1 + q.1) * (1 + q.1 * q.2.2.2.1)‖}
  have ho : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hs : ({0} : Set ℂ) ×ˢ K ⊆ U := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    obtain rfl : t = 0 := ht
    simpa [U] using (show ‖p.2.2.2‖ < r from lt_of_le_of_lt (hmax hp) hr)
  obtain ⟨V,W,hV,_,h0,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK ho hs
  have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (hV.mem_nhds (h0 (mem_singleton _))), eventually_gt_atTop 0]
    with n hn hn0
  intro p hp
  have h := hVW (show ((n : ℂ)⁻¹,p) ∈ V ×ˢ W from ⟨hn,hW hp⟩)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have e (a : ℂ) : 1 + (n : ℂ)⁻¹ * a = (n : ℂ)⁻¹ * (n + a) := by
    rw [mul_add, inv_mul_cancel₀ hn']
  have e1 : 1 + (n : ℂ)⁻¹ = (n : ℂ)⁻¹ * (n + 1) := by simpa using e 1
  simp only [U, mem_ofPred_eq, e, e1, norm_mul] at h
  apply (mul_lt_mul_iff_right₀ (show 0 < ‖(n : ℂ)⁻¹‖ * ‖(n : ℂ)⁻¹‖ by exact mul_self_pos.mpr (norm_ne_zero_iff.mpr (inv_ne_zero hn')))).mp
  simp only [norm_mul]
  convert h using 1 <;> ring

private lemma normal_of_rec (u : ℂ → ℂ → ℂ → ℕ → ℂ) (D : ℂ → Prop)
    (hr : ∀ a b c, D c → gaussRec a b c (u a b c))
    (hd : ∀ n p, D p.2.2.1 → ContinuousAt (gaussTerm u n) p) : gaussNormal u D := by
  intro K hK hs
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨fun _ => 0, summable_zero, by simp⟩
  obtain ⟨r,hr0,hr1,he⟩ := ratio_bound K hK hn fun p hp => (hs p hp).2
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (n : ℕ) : C(K, ℂ) := ⟨fun p => gaussTerm u n p,
    continuous_iff_continuousAt.mpr fun p =>
      (hd n p.val (hs _ p.property).1).comp continuous_subtype_val.continuousAt⟩
  refine ⟨fun n => ‖g n‖, ?_, fun n p hp => (g n).norm_coe_le_norm ⟨p,hp⟩⟩
  apply summable_of_ratio_norm_eventually_le hr1
  filter_upwards [he] with n h
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨p,hp⟩
  have hl := h p hp
  have hp' := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hl) hr0
  have e : ((n : ℂ) + 1) * (n + p.2.2.1) * gaussTerm u (n+1) p =
      ((n : ℂ) + p.1) * (n + p.2.1) * p.2.2.2 * gaussTerm u n p := by
    unfold gaussTerm
    rw [← mul_assoc, hr _ _ _ (hs p hp).1 n, pow_succ]
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left ((g n).norm_coe_le_norm ⟨p,hp⟩) hr0)
  change ‖gaussTerm u (n+1) p‖ ≤ r * ‖gaussTerm u n p‖
  apply (mul_le_mul_iff_right₀ hp').mp
  rw [← norm_mul, e, norm_mul, ← mul_assoc, mul_comm _ r]
  exact mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)

private lemma diff_rising (n : ℕ) : Differentiable ℂ (fun z => rising z n) := by
  induction n with
  | zero => simp [rising_eq_prod]
  | succ n ih =>
    simp_rw [rise_next]
    exact ih.mul (differentiable_id.add (differentiable_const _))

private lemma diff_reg (n : ℕ) : Differentiable ℂ (gaussTerm regGaussCoeff n) := by
  have ha := (diff_rising n).comp (show Differentiable ℂ (fun p : GaussPoint => p.1) by fun_prop)
  have hb := (diff_rising n).comp (show Differentiable ℂ (fun p : GaussPoint => p.2.1) by fun_prop)
  have hc := differentiable_one_div_Gamma.comp
    (show Differentiable ℂ (fun p : GaussPoint => p.2.2.1 + n) by fun_prop)
  unfold gaussTerm regGaussCoeff
  simp only [div_eq_mul_inv, mul_inv_rev]
  exact ((ha.mul hb).mul (hc.mul (differentiable_const _))).mul
    ((show Differentiable ℂ (fun p : GaussPoint => p.2.2.2) by fun_prop).pow n)

theorem regGauss_normal : Specs.regGauss_normal :=
  normal_of_rec _ _ (fun a b c _ => regGauss_recurrence a b c)
    (fun n p _ => (diff_reg n p).continuousAt)

theorem gauss_normal : Specs.gauss_normal := by
  apply normal_of_rec _ _ gauss_recurrence
  intro n p hp
  have hc : rising p.2.2.1 n ≠ 0 := by
    rw [rising_eq_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact mt eq_neg_of_add_eq_zero_left (hp i)
  unfold gaussTerm gaussCoeff
  have hd := (diff_rising n).continuous
  exact (((hd.comp continuous_fst).continuousAt.mul
    (hd.comp (continuous_fst.comp continuous_snd)).continuousAt).div
    (((hd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt).mul
    continuousAt_const) (mul_ne_zero hc (show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n))).mul (by fun_prop)

theorem regGauss_holomorphic : Specs.regGauss_holomorphic := by
  intro p hp
  have hnear : ∀ᶠ q : GaussPoint in 𝓝 p, ‖q.2.2.2‖ < 1 :=
    (show Continuous (fun q : GaussPoint => ‖q.2.2.2‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds hp)
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  obtain ⟨v,hv,hbound⟩ := regGauss_normal _ (isCompact_closedBall p R)
    fun q hq => ⟨trivial, hsub hq⟩
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let f := gaussTerm regGaussCoeff
  have hb (n : ℕ) (x : GaussPoint) (hx : x ∈ ball p r) :
      ‖fderiv ℂ (f n) x‖ ≤ (v n + v n) / r := by
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball (diff_reg n).differentiableOn _ hr
    intro y hy
    have hsmall : ball x r ⊆ closedBall p R := by
      apply Subset.trans _ ball_subset_closedBall
      apply ball_subset_ball'
      have := mem_ball.mp hx
      unfold r at *
      linarith
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hbound n y (hsmall hy))
      (hbound n x (hsmall (mem_ball_self hr))))
  have hsum : Summable (fun n => f n p) :=
    (regGauss_disk p.1 p.2.1 p.2.2.1 p.2.2.2 hp).1.summable
  have hd := hasFDerivAt_tsum_of_isPreconnected (f := f)
    (f' := fun n => fderiv ℂ (f n)) ((hv.add hv).div_const r)
    isOpen_ball (convex_ball p r).isPreconnected
    (fun n x _ => (diff_reg n x).hasFDerivAt) hb (mem_ball_self hr) hsum (mem_ball_self hr)
  apply hd.differentiableAt.congr_of_eventuallyEq
  filter_upwards [hnear] with q hq
  exact (regGauss_disk q.1 q.2.1 q.2.2.1 q.2.2.2 hq).1.tsum_eq.symm

end JointExpansions.AN14
