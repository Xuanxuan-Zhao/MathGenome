import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.KummerRemainder
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open MeasureTheory Set Complex Filter
noncomputable section
namespace JointExpansions.AN14

private def remK (a b : ℂ) (N : ℕ) (t : ℝ) :=
  ((1+t : ℝ) : ℂ) ^ (b-a-1) - kummerPolynomial a b N t

private lemma polyDeriv (a b : ℂ) (N : ℕ) (x : ℝ) :
    HasDerivAt (kummerPolynomial a b (N+1))
      ((b-a-1) * kummerPolynomial a (b-1) N x) x := by
  unfold kummerPolynomial
  simp only [Finset.sum_range_succ' _ N, pow_zero, mul_one, Finset.mul_sum]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro n _
  have h : rising (1+a-b) (n+1) = (1+a-b) * rising (1+a-(b-1)) n := by
    simp [rising, ascPochhammer_succ_left, Polynomial.eval_comp,
      show 1+a-(b-1) = 1+a-b+1 by ring]
  convert ((hasDerivAt_pow (n+1) (x : ℂ)).comp_ofReal.const_mul
    ((-1 : ℂ)^(n+1) * rising (1+a-b) (n+1) / ((n+1).factorial : ℂ))) using 1
  rw [h, Nat.factorial_succ, pow_succ]
  simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

private lemma remDeriv (a b : ℂ) (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (remK a b (N+1)) ((b-a-1) * remK a (b-1) N x) x := by
  have h := (Complex.hasStrictDerivAt_cpow_const (c := b-a-1)
    (ofReal_mem_slitPlane.mpr (show 0 < 1+x by linarith))).hasDerivAt.comp_ofReal
  have d := h.scomp x ((hasDerivAt_id' x).const_add 1)
  unfold remK
  rw [mul_sub, show b-1-a-1 = b-a-1-1 by ring]
  exact (by simpa [Function.comp_def] using d : HasDerivAt
    (fun t : ℝ => ((1+t : ℝ) : ℂ) ^ (b-a-1))
    ((b-a-1) * ((1+x : ℝ) : ℂ) ^ (b-a-1-1)) x).sub (polyDeriv a b N x)

private lemma expEnvelope (M c : ℝ) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 ≤ t → (1+t)^M ≤ D * Real.exp (c*t) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero M c hc).eventually
      (gt_mem_nhds zero_lt_one))
  let g := fun x : ℝ => x ^ M * Real.exp (-c*x)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (1:ℝ)) (b := T)).exists_bound_of_continuousOn
    (f := g) (by
      intro x hx
      have hx' : 0 < x := zero_lt_one.trans_le hx.1
      unfold g
      exact (ContinuousAt.mul (continuousAt_id.rpow_const (Or.inl hx'.ne'))
        (by fun_prop)).continuousWithinAt)
  refine ⟨max B 1 * Real.exp c, by positivity, fun t ht => ?_⟩
  have h : g (1+t) ≤ max B 1 := by
    rcases le_total (1+t) T with h | h
    · exact le_max_of_le_left ((le_abs_self _).trans (hB _ ⟨by linarith,h⟩))
    · exact le_max_of_le_right (hT _ h).le
  unfold g at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  rwa [mul_assoc, ← Real.exp_add, ← mul_one_add]

-- Each differentiation shifts b down by one. The mean value bound on [0,t]
-- restores one power of t, retaining the same exponential envelope.
private lemma remBound (N : ℕ) (c : ℝ) (hc : 0 < c)
    (K : Set (ℂ × ℂ)) (hk : IsCompact K) :
    ∃ A : ℝ, 0 < A ∧ ∀ a b : ℂ, (a,b) ∈ K → ∀ t : ℝ, 0 ≤ t →
      ‖remK a b N t‖ ≤ A * Real.exp (c*t) * t^N := by
  induction N generalizing K with
  | zero =>
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
      (f := fun p => (p.2-p.1-1).re) (by fun_prop)
    obtain ⟨D,hD,hd⟩ := expEnvelope M c hc
    refine ⟨D,hD,fun a b hab t ht => ?_⟩
    simp only [remK,kummerPolynomial,Finset.range_zero,Finset.sum_empty,sub_zero,
      norm_cpow_eq_rpow_re_of_pos (show 0 < 1+t by linarith),pow_zero,mul_one]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
      ((le_abs_self _).trans (hM _ hab))).trans (hd t ht)
  | succ N ih =>
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
      (f := fun p => p.2-p.1-1) (by fun_prop)
    obtain ⟨A,hA,ha⟩ := ih _ (hk.image (f := fun p => (p.1,p.2-1)) (by fun_prop))
    refine ⟨max M 1 * A,by positivity,fun a b hab t ht => ?_⟩
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := remK a b (N+1)) (a := 0) (b := t)
      (f' := fun x => (b-a-1) * remK a (b-1) N x)
      (C := max M 1 * (A * Real.exp (c*t) * t^N))
      (fun x hx => (remDeriv a b N x hx.1).hasDerivWithinAt)
      (by
        intro x hx
        rw [norm_mul]
        refine mul_le_mul ((hM _ hab).trans (le_max_left _ _)) ?_ (norm_nonneg _) (by positivity)
        refine (ha a (b-1) ⟨(a,b),hab,rfl⟩ x hx.1).trans ?_
        have hx0 := hx.1
        gcongr <;> exact hx.2.le)
      t ⟨ht,le_rfl⟩
    have h0 : remK a b (N+1) 0 = 0 := by
      simp [remK,kummerPolynomial,Finset.sum_range_succ',rising]
    rw [h0,sub_zero,sub_zero] at h
    exact h.trans_eq (by rw [pow_succ]; ring)

-- Reserve c units of sector decay for the envelope. The remaining decay
-- gives a single Gamma majorant on the whole ray, even when ‖z‖ = 1.
private lemma errorBound (a b z : ℂ) (N : ℕ) (ha : 0 < a.re)
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c) (hz : 1 ≤ ‖z‖)
    (hr : c * ‖z‖ + c ≤ z.re)
    (h : ∀ t : ℝ, 0 ≤ t → ‖remK a b N t‖ ≤ A * Real.exp (c*t) * t^N) :
    IntegrableOn (kummerError a b z N) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), ‖kummerError a b z N t‖) ≤
      (A * c ^ (-(a.re + N : ℝ)) * Real.Gamma (a.re + N)) * ‖z‖ ^ (-a.re - (N : ℝ)) := by
  let β := a.re + (N : ℝ)
  let r := c * ‖z‖
  have hz' : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hr' : 0 < r := mul_pos hc hz'
  have hb : 0 < β := by unfold β; positivity
  let g := fun t : ℝ => t ^ (β - 1) * Real.exp (-(r*t))
  have hi : IntegrableOn g (Ioi 0) := by
    simpa [g,neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < β - 1 by linarith) (show (0 : ℝ) < 1 by norm_num) hr'
  have hm : ContinuousOn (kummerError a b z N) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    apply ContinuousAt.continuousWithinAt
    unfold kummerError kummerPolynomial
    refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) (ContinuousAt.sub ?_ (by fun_prop))
    · exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr ht')).comp
        continuous_ofReal.continuousAt
    · exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr
        (show 0 < 1+t by linarith))).comp (f := fun x : ℝ => ((1+x : ℝ) : ℂ)) (by fun_prop)
  have hd : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖kummerError a b z N t‖ ≤ A * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change ‖exp (-(z*t)) * (t : ℂ) ^ (a-1) * remK a b N t‖ ≤ _
    rw [norm_mul,norm_mul,norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
      norm_cpow_eq_rpow_re_of_pos ht',sub_re,one_re]
    refine (mul_le_mul_of_nonneg_left (h t ht'.le) (by positivity)).trans ?_
    have he : Real.exp (-(z.re*t)) * Real.exp (c*t) ≤ Real.exp (-(r*t)) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      change r+c ≤ z.re at hr
      nlinarith [mul_le_mul_of_nonneg_right hr ht'.le]
    unfold g
    rw [show β-1 = a.re-1+(N:ℝ) by unfold β; ring, Real.rpow_add ht',
      Real.rpow_natCast]
    calc
      _ = A * (t ^ (a.re - 1) * t^N *
          (Real.exp (-(z.re*t)) * Real.exp (c*t))) := by ring
      _ ≤ _ := by gcongr
  have hi' := hi.integrable.const_mul A
  have he := hi'.mono' (hm.aestronglyMeasurable measurableSet_Ioi) hd
  refine ⟨he,(integral_mono_ae he.norm hi' hd).trans_eq ?_⟩
  rw [integral_const_mul]
  unfold g
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr', one_div,
    Real.inv_rpow hr'.le, ← Real.rpow_neg hr'.le, Real.mul_rpow hc.le hz'.le]
  unfold β
  rw [neg_add,sub_eq_add_neg]
  ring

theorem kummerRemainder : Specs.kummerRemainder := by
  intro K hk hp N _ δ hd hd'
  let θ := Real.pi / 2 - δ
  have hθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo (by unfold θ; constructor <;> linarith [Real.pi_pos])
  let c := Real.cos θ / 2
  have hc : 0 < c := half_pos hθ
  obtain ⟨A,hA,h⟩ := remBound N c hc K hk
  let β := fun p : ℂ × ℂ => p.1.re + (N : ℝ)
  let D := fun p => A * c ^ (-β p) * Real.Gamma (β p)
  have hdcont : ContinuousOn D K := by
    intro p hpk
    have hb : 0 < β p := add_pos_of_pos_of_nonneg (hp p hpk) (Nat.cast_nonneg N)
    have hb' : ContinuousAt β p := by unfold β; fun_prop
    have hg : ContinuousAt Real.Gamma (β p) :=
      (Real.differentiableAt_Gamma (fun n => ne_of_gt
        (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg n)) hb))).continuousAt
    exact (ContinuousAt.mul (continuousAt_const.mul
      (continuousAt_const.rpow hb'.neg (Or.inl hc.ne'))) (hg.comp hb')).continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hdcont
  refine ⟨max B 1,by positivity,fun a b hab z hz hzθ => ?_⟩
  have hz' : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hr : c * ‖z‖ + c ≤ z.re := by
    have hl := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg)
      (show θ ≤ Real.pi by unfold θ; linarith [Real.pi_pos]) hzθ
    rw [Real.cos_abs, Complex.cos_arg (norm_pos_iff.mp hz'), le_div_iff₀ hz'] at hl
    have hl' : 2*c * ‖z‖ ≤ z.re := by rw [show 2*c = Real.cos θ by unfold c; ring]; exact hl
    nlinarith [mul_le_mul_of_nonneg_left hz hc.le]
  obtain ⟨hi,he⟩ := errorBound a b z N (hp _ hab) A c hA hc hz hr (h a b hab)
  refine ⟨hi,he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  exact ((le_abs_self (D (a,b))).trans (hB _ hab)).trans (le_max_left _ _)

end JointExpansions.AN14
