import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Harmonic
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarmonicRemovable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Harmonic.Poisson

open D12Complex Filter Metric Set InnerProductSpace
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.Harmonic

theorem log_norm_harmonic : log_norm_harmonic_type := by
  intro U f hf
  have hd : DifferentiableOn ℂ f U :=
    fun z hz => (hf.2 z hz).differentiableWithinAt
  have hopen : IsOpen (U ∩ {z | f z ≠ 0}) :=
    hd.continuousOn.isOpen_inter_preimage hf.1 isClosed_singleton.isOpen_compl
  apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hopen).2
  intro z hz
  exact (hd.analyticAt (hf.1.mem_nhds hz.1)).harmonicAt_log_norm hz.2

theorem harmonic_pullback : harmonic_pullback_type :=
  HarmonicFoundation.harmonicOn_comp_holomorphic

theorem harmonic_mean_value : harmonic_mean_value_type := by
  intro U u hu a r hr hsub
  exact MeanValueStrongPrinciple.circle_average_eq hu hr.le hsub

theorem harmonic_maximum : harmonic_maximum_type :=
  MeanValueStrongPrinciple.harmonic_maximum

theorem harmonic_minimum : harmonic_minimum_type :=
  MeanValueStrongPrinciple.harmonic_minimum

theorem harmonic_boundary_maximum : harmonic_boundary_maximum_type :=
  BoundaryMaximum.harmonic_boundary_maximum

theorem harmonic_boundary_minimum : harmonic_boundary_minimum_type :=
  BoundaryMaximum.harmonic_boundary_minimum

theorem harmonic_removable : harmonic_removable_type :=
  HarmonicRemovable.locally_bounded_harmonic_removable

open Complex Real

/-- The Schwarz integral of real boundary data, translated to use the kernel at zero. -/
private noncomputable def schwarzExtension (a : ℂ) (R : ℝ) (u : ℂ → ℝ) (w : ℂ) : ℂ :=
  circleAverage (fun z => herglotzRieszKernel 0 (w - a) z • (u (z + a) : ℂ)) 0 R

private lemma schwarz_analytic {a : ℂ} {R : ℝ} {u : ℂ → ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (sphere a R)) :
    AnalyticOnNhd ℂ (schwarzExtension a R u) (ball a R) := by
  have hc : ContinuousOn (fun z : ℂ => (u (z + a) : ℂ)) (sphere 0 R) :=
    continuous_ofReal.comp_continuousOn (hu.comp (by fun_prop) (by
      intro z hz
      simpa [mem_sphere_iff_norm] using hz))
  have han := analyticOnNhd_circleAverage_herglotzRieszKernel_smul
    (hc.circleIntegrable hR.le)
  intro w hw
  have hn : w - a ∉ sphere 0 |R| := by
    simpa [mem_sphere_iff_norm, abs_of_pos hR] using (mem_ball_iff_norm.mp hw).ne
  have ht : AnalyticAt ℂ (fun z : ℂ => z - a) w := analyticAt_id.sub analyticAt_const
  exact (han (w - a) hn).comp (f := fun z : ℂ => z - a) ht

private lemma schwarz_re {a : ℂ} {R : ℝ} {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (closedBall a R)) :
    EqOn (fun w => (schwarzExtension a R u w).re) u (ball a R) := by
  intro w hw
  have hR := pos_of_mem_ball hw
  have hn : w - a ∉ sphere 0 |R| := by
    simpa [mem_sphere_iff_norm, abs_of_pos hR] using (mem_ball_iff_norm.mp hw).ne
  have hc : ContinuousOn (fun z : ℂ => u (z + a)) (sphere 0 R) :=
    (hu.continuousOn.mono sphere_subset_closedBall).comp (by fun_prop) (by
      intro z hz
      simpa [mem_sphere_iff_norm] using hz)
  unfold schwarzExtension
  dsimp only
  rw [re_circleAverage_herglotzRieszKernel_smul (hc.circleIntegrable hR.le) hn,
    ← hu.circleAverage_re_herglotzRieszKernel_smul hw,
    ← circleAverage_map_add_const (c := a)]
  simp only [Pi.smul_apply', Function.comp_apply, herglotzRieszKernel_add_const]
  rfl

private lemma schwarz_tendsto {ι : Type*} {l : Filter ι} {a : ℂ} {r : ℝ}
    {u : ι → ℂ → ℝ} {h : ℂ → ℝ} (hr : 0 < r)
    (hc : ∀ᶠ i in l, ContinuousOn (u i) (sphere a (2 * r)))
    (hh : ContinuousOn h (sphere a (2 * r)))
    (hu : TendstoUniformlyOn u h l (sphere a (2 * r))) :
    TendstoUniformlyOn (fun i => schwarzExtension a (2 * r) (u i))
      (schwarzExtension a (2 * r) h) l (ball a r) := by
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hc, hu (ε / 4) (by positivity)] with i hi hui w hw
  have hw' : ‖w - a‖ < r := mem_ball_iff_norm.mp hw
  have hrad : |2 * r| = 2 * r := abs_of_pos (by positivity)
  let K := herglotzRieszKernel 0 (w - a)
  have hK : ContinuousOn K (sphere 0 (2 * r)) := by
    rw [← hrad]
    apply continuousOn_herglotzRieszKernel_sphere
    simp only [hrad, mem_sphere_iff_norm, sub_zero]
    linarith
  have hcon (v : ℂ → ℝ) (hv : ContinuousOn v (sphere a (2 * r))) :
      ContinuousOn (fun z : ℂ => K z • (v (z + a) : ℂ)) (sphere 0 (2 * r)) :=
    hK.smul (continuous_ofReal.comp_continuousOn (hv.comp (by fun_prop) (by
      intro z hz
      simpa [mem_sphere_iff_norm] using hz)))
  have hh' := hcon h hh
  have hi' := hcon (u i) hi
  have hR : 0 ≤ 2 * r := by positivity
  rw [dist_eq_norm]
  unfold schwarzExtension
  rw [← circleAverage_fun_sub (hh'.circleIntegrable hR) (hi'.circleIntegrable hR)]
  apply lt_of_le_of_lt norm_circleAverage_le_circleAverage_norm
  apply lt_of_le_of_lt (b := 3 * (ε / 4)) _ (by linarith)
  apply circleAverage_mono_on_of_le_circle ((hh'.sub hi').norm.circleIntegrable hR)
  intro z hz
  rw [hrad, mem_sphere_iff_norm, sub_zero] at hz
  have hz' : z + a ∈ sphere a (2 * r) := by simpa [mem_sphere_iff_norm] using hz
  change ‖K z • (h (z + a) : ℂ) - K z • (u i (z + a) : ℂ)‖ ≤ _
  rw [← smul_sub, norm_smul, ← ofReal_sub, Complex.norm_real, ← dist_eq_norm]
  -- The inner disk stays at distance at least r from the integration circle.
  have hden : r ≤ ‖z - (w - a)‖ := by
    linarith [norm_sub_norm_le z (w - a)]
  have hKb : ‖K z‖ ≤ 3 := by
    simp only [K, herglotzRieszKernel_def, sub_zero, norm_div]
    apply (div_le_iff₀ (hr.trans_le hden)).2
    linarith [norm_add_le z (w - a)]
  exact mul_le_mul hKb (hui _ hz').le dist_nonneg (by norm_num)

/-- The operator taking c to the real-linear map z ↦ Re(cz). -/
private noncomputable def realDerivativeMap : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp
    ((ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).comp
      ((ContinuousLinearMap.mul ℂ ℂ).restrictScalars ℝ))

private lemma fderiv_of_eq_re {v : ℂ → ℝ} {F : ℂ → ℂ} {x : ℂ}
    (hF : DifferentiableAt ℂ F x) (heq : (fun z => (F z).re) =ᶠ[𝓝 x] v) :
    fderiv ℝ v x = realDerivativeMap (deriv F x) := by
  rw [← heq.fderiv_eq]
  have hd := Complex.reCLM.hasFDerivAt.comp x
    (hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (⇑Complex.reCLM ∘ F) x = _
  rw [hd.fderiv]
  ext y
  simp [realDerivativeMap, mul_comm]

private lemma harmonic_limit_on_ball {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ℂ} {r : ℝ} {u : ι → ℂ → ℝ} {h : ℂ → ℝ} (hr : 0 < r)
    (hharm : ∀ᶠ i in l, HarmonicOnNhd (u i) (closedBall a (2 * r)))
    (hu : TendstoUniformlyOn u h l (closedBall a (2 * r))) :
    HarmonicOnNhd h (ball a r) ∧
    TendstoLocallyUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ h) l (ball a r) := by
  let S := ball a r
  let F := fun i => schwarzExtension a (2 * r) (u i)
  let G := schwarzExtension a (2 * r) h
  have hsub : S ⊆ ball a (2 * r) := ball_subset_ball (by linarith)
  have hc : ∀ᶠ i in l, ContinuousOn (u i) (sphere a (2 * r)) :=
    hharm.mono fun i hi => hi.continuousOn.mono sphere_subset_closedBall
  have hh := (hu.continuousOn (hharm.mono fun _ hi => hi.continuousOn).frequently).mono
    sphere_subset_closedBall
  have hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) S :=
    hc.mono fun i hi => (schwarz_analytic (by positivity) hi).differentiableOn.mono hsub
  have hFG : TendstoLocallyUniformlyOn F G l S :=
    (schwarz_tendsto hr hc hh (hu.mono sphere_subset_closedBall)).tendstoLocallyUniformlyOn
  have hG : DifferentiableOn ℂ G S := hFG.differentiableOn hF isOpen_ball
  have huF : ∀ᶠ i in l, EqOn (fun z => (F i z).re) (u i) S :=
    hharm.mono fun i hi => (schwarz_re hi).mono hsub
  -- Each harmonic input agrees with the real part of its Schwarz integral.
  have hhG : EqOn (fun z => (G z).re) h S := by
    intro z hz
    apply tendsto_nhds_unique
      ((continuous_re.tendsto _).comp (hFG.tendsto_at hz))
    apply (hu.tendsto_at (ball_subset_closedBall (hsub hz))).congr'
    exact huF.mono fun i hi => (hi hz).symm
  constructor
  · intro z hz
    have hn : S ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    exact (harmonicAt_congr_nhds (mem_of_superset hn fun w hw => hhG hw)).mp
      (hG.analyticAt hn).harmonicAt_re
  · have hconv := realDerivativeMap.uniformContinuous.comp_tendstoLocallyUniformlyOn
      (hFG.deriv hF isOpen_ball)
    refine (hconv.congr_inseparable ?_).congr_right ?_
    · filter_upwards [hF, huF] with i hi heq z hz
      have hn := isOpen_ball.mem_nhds hz
      exact Inseparable.of_eq (fderiv_of_eq_re ((hi z hz).differentiableAt hn)
        (mem_of_superset hn fun w hw => heq hw)).symm
    · intro z hz
      have hn := isOpen_ball.mem_nhds hz
      exact (fderiv_of_eq_re ((hG z hz).differentiableAt hn)
        (mem_of_superset hn fun w hw => hhG hw)).symm

theorem harmonic_derivative_convergence : harmonic_derivative_convergence_type := by
  intro ι l _ U u h hU hlocal hu
  have hball : ∀ a ∈ U, ∃ r > 0, ball a r ⊆ U ∧
      HarmonicOnNhd h (ball a r) ∧
      TendstoLocallyUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ h) l (ball a r) := by
    intro a ha
    obtain ⟨R, hR, hRfam⟩ := hlocal a ha
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU a ha
    let r := min R δ / 3
    have hr : 0 < r := by dsimp [r]; positivity
    have hrR : 2 * r < R := by
      dsimp [r]
      linarith [min_le_left R δ]
    have hrδ : 2 * r < δ := by
      dsimp [r]
      linarith [min_le_right R δ]
    have hsub := (closedBall_subset_ball hrδ).trans hδU
    have hsmall : ball a r ⊆ closedBall a (2 * r) := fun _ hz =>
      mem_closedBall.mpr ((mem_ball.mp hz).le.trans (by linarith))
    have hc := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall a (2 * r))).mp (hu.mono hsub)
    refine ⟨r, hr, hsmall.trans hsub, harmonic_limit_on_ball hr ?_ hc⟩
    exact hRfam.mono fun i hi =>
      ((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mp hi).mono
        (closedBall_subset_ball hrR)
  constructor
  · apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hU).mpr
    intro a ha
    obtain ⟨r, hr, _, hh, _⟩ := hball a ha
    exact hh a (mem_ball_self hr)
  · rw [hU.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro a ha
    obtain ⟨r, hr, _, _, hd⟩ := hball a ha
    exact (isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hd) a (mem_ball_self hr)

end YeChenExp
