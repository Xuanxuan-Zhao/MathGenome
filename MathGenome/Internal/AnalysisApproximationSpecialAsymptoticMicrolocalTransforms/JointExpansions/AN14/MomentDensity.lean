import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.MomentDensity
import MathGenome.Internal.FourierSobolev.P102.U3.FourierInversion
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open MeasureTheory Filter ProbabilityTheory
open scoped Topology FourierTransform InnerProductSpace
namespace JointExpansions.AN14

variable {μ : Measure ℝ} {a : ℝ}

private lemma majorant (h : Integrable (fun x => Real.exp (2*a*|x|)) μ)
    {b : ℝ} (hb : b < a) (n : ℕ) :
    MemLp (fun x => |x|^n * Real.exp (b*|x|)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
  have H := integrable_pow_abs_mul_exp_of_integrable_exp_mul
    (μ := μ) (X := fun x => |x|) (v := 2*b) (t := 2*a-2*b)
    (by linarith) (by rwa [show 2*b+(2*a-2*b) = 2*a by ring])
    (by
      apply h.mono' (by fun_prop)
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)) (n*2)
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, ← Real.exp_nat_mul,
    Nat.cast_ofNat, ← mul_assoc, abs_abs] using H

private lemma estimate (n : ℕ) (x : ℝ) {z : ℂ} {b : ℝ} (hz : |z.re| ≤ b) :
    ‖(x : ℂ)^n * Complex.exp (z*x)‖ ≤ |x|^n * Real.exp (b*|x|) := by
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

private lemma momentInt (h : Integrable (fun x => Real.exp (2*a*|x|)) μ)
    (f : Lp ℂ 2 μ) {z : ℂ} (hz : |z.re| < a) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ)^n * Complex.exp (z*x) * f x) μ := by
  refine MemLp.integrable_mul (p := 2) (f := fun x : ℝ => (x : ℂ)^n * Complex.exp (z*x)) ?_ (Lp.memLp f)
  exact (majorant h hz n).mono' (by fun_prop) (ae_of_all _ fun x => estimate (z := z) n x le_rfl)

private lemma momentDeriv (h : Integrable (fun x => Real.exp (2*a*|x|)) μ)
    (f : Lp ℂ 2 μ) {z : ℂ} (hz : |z.re| < a) (n : ℕ) :
    HasDerivAt (momentIntegral μ f n) (momentIntegral μ f (n+1) z) z := by
  obtain ⟨b,hb,hba⟩ := exists_between hz
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u : ℂ => fun x : ℝ => (x : ℂ)^n * Complex.exp (u*x) * f x)
    (F' := fun u : ℂ => fun x : ℝ => (x : ℂ)^(n+1) * Complex.exp (u*x) * f x)
    (bound := fun x => |x|^(n+1) * Real.exp (b*|x|) * ‖f x‖)
    (s := {u : ℂ | |u.re| < b})
    ((isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hb)
    ?_ (momentInt h f hz n) (momentInt h f hz (n+1)).aestronglyMeasurable
    ?_ ((majorant h hba (n+1)).integrable_mul (Lp.memLp f).norm) ?_).2
  · exact .of_forall fun u => ((show Continuous (fun x : ℝ =>
      (x : ℂ)^n * Complex.exp (u*x)) by fun_prop).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
  · filter_upwards with x u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (estimate _ _ (le_of_lt hu)) (norm_nonneg _)
  · filter_upwards with x u _
    convert ((((hasDerivAt_id' u).mul_const (x : ℂ)).cexp.const_mul
      ((x : ℂ)^n)).mul_const (f x)) using 1
    ring

private lemma iterMoment (h : Integrable (fun x => Real.exp (2*a*|x|)) μ)
    (f : Lp ℂ 2 μ) (n : ℕ) {z : ℂ} (hz : |z.re| < a) :
    iteratedDeriv n (momentIntegral μ f 0) z = momentIntegral μ f n z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (momentIntegral μ f 0) =ᶠ[𝓝 z] momentIntegral μ f n := by
      filter_upwards [(isOpen_lt Complex.continuous_re.abs (continuous_const (y := a))).mem_nhds hz]
        with u hu using ih hu
    exact (he.deriv_eq).trans (momentDeriv h f hz n).deriv

private lemma stripZero {F : ℂ → ℂ} (ha : 0 < a)
    (hd : DifferentiableOn ℂ F {z : ℂ | |z.re| < a})
    (hz : ∀ n, iteratedDeriv n F 0 = 0) :
    Set.EqOn F 0 {z : ℂ | |z.re| < a} := by
  have hc : Convex ℝ {z : ℂ | |z.re| < a} := by
    simp_rw [abs_lt]
    exact (convex_halfSpace_gt Complex.reLm.isLinear (-a)).inter
      (convex_halfSpace_lt Complex.reLm.isLinear a)
  apply (hd.analyticOnNhd (isOpen_lt Complex.continuous_re.abs continuous_const)
    ).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc.isPreconnected
      (z₀ := 0) (by simpa using ha)
  have hb : Metric.ball (0 : ℂ) a ⊆ {z : ℂ | |z.re| < a} := by
    intro z h
    exact (Complex.abs_re_le_norm z).trans_lt (by simpa [Metric.mem_ball] using h)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) ha] with z h
  change F z = (0 : ℂ)
  simpa only [hz, smul_zero, tsum_zero, Pi.zero_apply] using (Complex.taylorSeries_eq_on_ball (hd.mono hb) h).symm

private lemma denseSpan {p : ℕ → Lp ℂ 2 μ}
    (h : ∀ f : Lp ℂ 2 μ, (∀ n, inner ℂ (p n) f = 0) → f = 0) :
    Dense (↑(Submodule.span ℂ (Set.range p)) : Set (Lp ℂ 2 μ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  exact (Submodule.eq_bot_iff _).mpr fun f hf =>
    h f fun n => hf (p n) (Submodule.subset_span (Set.mem_range_self n))

theorem momentDensity : MomentDensityStatement := by
  intro w hw hw0 a ha μ h
  have hzero : |(0 : ℂ).re| < a := by simpa using ha
  have hm (n : ℕ) : MemLp (fun x : ℝ => (x : ℂ)^n) 2 μ := by
    apply (majorant h ha n).mono' (by fun_prop)
    filter_upwards with x
    simp
  let p := fun n => (hm n).toLp _
  have hp (n : ℕ) : ⇑(p n) =ᵐ[μ] fun x : ℝ => (x : ℂ)^n := (hm n).coeFn_toLp
  let S := {z : ℂ | |z.re| < a}
  have hd (f : Lp ℂ 2 μ) : DifferentiableOn ℂ (momentIntegral μ f 0) S :=
    fun _ hz => (momentDeriv h f hz 0).differentiableAt.differentiableWithinAt
  have aux (f : Lp ℂ 2 μ) (ho : ∀ n, inner ℂ (p n) f = 0) :
      let F := momentIntegral μ f 0
      let g := fun x => (w x : ℂ) * f x
      Set.EqOn F 0 S ∧ Integrable g ∧
        (∀ ξ : ℝ, 𝓕 g ξ = F (-2 * Real.pi * ξ * Complex.I)) ∧
        𝓕 g = 0 ∧ g =ᵐ[volume] 0 ∧ f = 0 := by
    intro F g
    have hF : Set.EqOn F 0 S := by
      apply stripZero ha (hd f)
      intro n
      rw [iterMoment h f n hzero]
      refine Eq.trans ?_ (ho n)
      rw [L2.inner_def, momentIntegral]
      apply integral_congr_ae
      filter_upwards [hp n] with x hx
      simp [hx, mul_comm]
    have hw' : Measurable (fun x => ENNReal.ofReal (w x)) := hw.ennreal_ofReal
    have hf : Integrable (⇑f) μ := by simpa using momentInt h f hzero 0
    have hg : Integrable g := by
      simpa [g, Complex.real_smul, ENNReal.toReal_ofReal, hw0] using
        (integrable_withDensity_iff_integrable_smul' hw' (by simp)).mp hf
    have he (ξ : ℝ) : 𝓕 g ξ = F (-2 * Real.pi * ξ * Complex.I) := by
      unfold F momentIntegral μ
      rw [Real.fourier_real_eq_integral_exp_smul,
        integral_withDensity_eq_integral_toReal_smul hw' (by simp)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [g, pow_zero, one_mul, smul_eq_mul, Complex.real_smul,
        ENNReal.toReal_ofReal (hw0 x), Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat]
      ring_nf
    have ht : 𝓕 g = 0 := by
      funext ξ
      rw [he]
      exact hF (by simp [S, ha])
    have hi := P102.U3.FourierInversion.fourierInv_fourier_ae hg
      (by rw [ht]; exact integrable_zero ..)
    have hg0 : g =ᵐ[volume] 0 := by
      rw [ht] at hi
      have hz : 𝓕⁻ (0 : ℝ → ℂ) = (0 : ℝ → ℂ) := by
        funext x
        simp [Real.fourierInv_eq]
      rw [hz] at hi
      exact hi.symm
    refine ⟨hF, hg, he, ht, hg0, Lp.ext ?_⟩
    apply EventuallyEq.trans _ (Lp.coeFn_zero ..).symm
    apply (ae_withDensity_iff hw').mpr
    filter_upwards [hg0] with x hx hxw
    exact (mul_eq_zero.mp hx).resolve_left (by
      intro heq
      exact hxw (by simp [Complex.ofReal_eq_zero.mp heq]))
  refine ⟨p, hp, denseSpan (fun f ho => (aux f ho).2.2.2.2.2), ?_⟩
  intro f
  exact ⟨hd f, fun z hz n => ⟨momentInt h f hz n, iterMoment h f n hz⟩, aux f⟩

end JointExpansions.AN14
