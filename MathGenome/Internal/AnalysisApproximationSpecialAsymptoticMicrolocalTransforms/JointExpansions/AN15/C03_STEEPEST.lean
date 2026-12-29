import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_STEEPEST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianTaylor
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.SaddleChart
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.HomotopyIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Batteries.Tactic.OpenPrivate

open D12Complex Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff
noncomputable section
namespace JointExpansions.AN15
open private lap sl D e from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianTaylor

private abbrev E := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
private lemma lineD {g : Space 1 → ℂ} (hg : ContDiff ℝ ∞ g) :
    deriv (g ∘ E) = D (e 1 0) g ∘ E := by
  funext x
  have h := ((hg.differentiable (by simp) (E x)).hasFDerivAt.comp_hasDerivAt x
    E.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt).deriv
  have he : E 1 = e 1 0 := by
    ext i
    fin_cases i
    simp [E, e, EuclideanSpace.basisFun_apply]
  change deriv (g ∘ E) x = fderiv ℝ g (E x) (e 1 0)
  rw [← he]
  exact h

open private sd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianTaylor
private lemma jets {g : Space 1 → ℂ} {b : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hb : AnalyticAt ℂ b 0)
    (h : g ∘ E =ᶠ[𝓝 0] fun t : ℝ => b t) (j : ℕ) :
    (laplacian^[j] g) 0 = iteratedDeriv (2*j) b 0 := by
  have aux {f : Space 1 → ℂ} {a : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
      (ha : AnalyticAt ℂ a 0) (he : f ∘ E =ᶠ[𝓝 0] fun t : ℝ => a t) :
      D (e 1 0) f ∘ E =ᶠ[𝓝 0] fun t : ℝ => deriv a t := by
    rw [← lineD hf]
    apply he.deriv.trans
    filter_upwards [Complex.continuous_ofReal.continuousAt (x := 0) |>.eventually
      (show ∀ᶠ z in 𝓝 ((0 : ℝ) : ℂ), AnalyticAt ℂ a z by simpa using ha.eventually_analyticAt)] with t ht
    exact ht.differentiableAt.hasDerivAt.comp_ofReal.deriv
  induction j generalizing g b with
  | zero => simpa [show E 0 = 0 from E.map_zero] using h.eq_of_nhds
  | succ j ih =>
    rw [Function.iterate_succ_apply, Nat.mul_succ, iteratedDeriv_succ', iteratedDeriv_succ']
    apply ih (sl hg) hb.deriv.deriv
    rw [lap hg]
    simpa [Finset.univ_unique] using aux (sd hg _) hb.deriv (aux hg hb h)

private def weight (L t : ℝ) := Real.exp (-(L/2)*t^2)
private lemma gaussianLine {g : ℝ → ℂ} {b : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hb : AnalyticAt ℂ b 0)
    (h : g =ᶠ[𝓝 0] fun t : ℝ => b t) (N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, ∀ L : ℝ, 0 < L → ∃ R : ℂ, ‖R‖ ≤ C / L^N ∧
      (∫ t, weight L t • g t) = (Real.sqrt (2 * Real.pi / L) : ℂ) *
        ((∑ j ∈ Finset.range N, iteratedDeriv (2*j) b 0 /
          (2^j * (j.factorial : ℂ) * (L : ℂ)^j)) + R) := by
  let G := g ∘ E.symm
  have hG : ContDiff ℝ ∞ G := hg.comp E.symm.contDiff
  have hi : G ∘ E =ᶠ[𝓝 0] fun t : ℝ => b t := by
    simpa [G, Function.comp_def] using h
  obtain ⟨C,hC⟩ := (gaussianTaylor 1 N hN).1 G hG
    (hc.comp_homeomorph E.symm.toHomeomorph)
  refine ⟨C, fun L hL => ?_⟩
  obtain ⟨R,hR,he⟩ := hC L hL
  refine ⟨R,hR,?_⟩
  rw [← E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    change weight L x • g x = Real.exp (-(L / 2) * ‖E x‖ ^ 2) • g (E.symm (E x))
    erw [E.norm_map x, E.symm_apply_apply x, Real.norm_eq_abs, sq_abs]; rfl
  · simp [Real.sqrt_eq_rpow, Complex.real_smul, jets hG hb hi, mul_add]

private lemma absorb (N : ℕ) (K d : ℝ) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, K * Real.exp (-d * L) / Real.sqrt (2 * Real.pi / L) ≤ 1 / L^N := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N : ℝ) + 1/2) d hd).const_mul K
  filter_upwards [ht.eventually (gt_mem_nhds (show K * 0 < Real.sqrt (2 * Real.pi) by
    rw [mul_zero]; positivity)), eventually_gt_atTop 0] with L h hL
  rw [Real.rpow_add hL, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h
  rw [Real.sqrt_div (by positivity)]
  have hs : 0 < Real.sqrt L := by positivity
  have hp : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp
  rw [neg_mul] at h
  linarith

private lemma cutoff {r : ℝ} (hr : 0 < r) {b : ℂ → ℂ}
    (hb : ∀ t : ℝ, |t| < r → AnalyticAt ℂ b t) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (g =ᶠ[𝓝 0] fun t : ℝ => b t) ∧
      (∀ t, r ≤ |t| → g t = 0) ∧
      (∀ t, |t| ≤ r/4 → g t = b t) ∧
      ∀ t : ℝ, ‖b t - g t‖ ≤ ‖b t‖ := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r/4, r/2, by positivity, by linarith⟩
  have hz (t : ℝ) (ht : r/2 ≤ |t|) : χ t = 0 :=
    χ.zero_of_le_dist (by simpa [Real.dist_eq, χ] using ht)
  refine ⟨fun t => χ t • b t, contDiff_iff_contDiffAt.mpr ?_,
    χ.hasCompactSupport.smul_right (f' := fun t : ℝ => b t), ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases h : |t| < r
    · exact χ.contDiffAt.smul (((hb t h).contDiffAt.restrict_scalars ℝ).comp t
        Complex.ofRealCLM.contDiff.contDiffAt)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_abs.continuousAt.eventually
        (lt_mem_nhds (show r/2 < |t| by linarith))] with x hx
      simp [hz x hx.le]
  · filter_upwards [χ.eventuallyEq_one] with t ht
    simp [ht]
  · intro t ht
    simp [hz t (by linarith)]
  · intro t ht
    change χ t • b t = b t
    rw [χ.one_of_mem_closedBall (x := t) (by simpa [Metric.mem_closedBall, Real.dist_eq, χ] using ht), one_smul]
  · intro t
    rw [show b t - χ t • b t = (1 - χ t) • b t by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ χ.nonneg)

private lemma compareIntegral {p q L d : ℝ} {A F g : ℝ → ℂ}
    (hpq : p ≤ q) (hA : IntervalIntegrable A volume p q)
    (hF : IntervalIntegrable F volume p q) (hg : Continuous g)
    (hz : ∀ t ∉ Ioc p q, g t = 0)
    (h : ∀ t ∈ Icc p q, ‖F t - weight L t • g t‖ ≤ Real.exp (-d*L) * ‖A t‖) :
    ‖(∫ t in p..q, F t) - ∫ t, weight L t • g t‖ ≤
      (∫ t in p..q, ‖A t‖) * Real.exp (-d*L) := by
  have hw : IntervalIntegrable (fun t => weight L t • g t) volume p q :=
    (show Continuous (fun t => weight L t • g t) by unfold weight; fun_prop).intervalIntegrable _ _
  have he : (∫ t in p..q, weight L t • g t) = ∫ t, weight L t • g t := by
    rw [intervalIntegral.integral_of_le hpq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by simp [hz t ht]
  rw [← he, ← intervalIntegral.integral_sub hF hw, mul_comm, ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hpq).trans
    (intervalIntegral.integral_mono_on hpq (hF.sub hw).norm (hA.norm.const_mul _) h)

private lemma localBound {t r L d : ℝ} {A g : ℂ} (hr : 0 < r) (hL : 0 < L)
    (hd : d ≤ (r/4)^2/2) (h : |t| ≤ r/4 → g = A) (hg : ‖A - g‖ ≤ ‖A‖) :
    ‖Complex.exp (-(L : ℂ) * ((t : ℂ)^2/2)) * A - weight L t • g‖ ≤
      Real.exp (-d*L) * ‖A‖ := by
  have he : Complex.exp (-(L : ℂ) * ((t : ℂ)^2/2)) = (weight L t : ℂ) := by
    unfold weight
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [he, ← Complex.real_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < weight L t from Real.exp_pos _)]
  by_cases ht : |t| ≤ r/4
  · rw [h ht, sub_self, norm_zero, mul_zero]; positivity
  · refine mul_le_mul (Real.exp_le_exp.mpr ?_) hg (norm_nonneg _) (Real.exp_pos _).le
    have ht' : d ≤ t^2/2 := by
      have he' := pow_le_pow_left₀ (by positivity : 0 ≤ r/4) (le_of_not_ge ht) 2
      rw [sq_abs] at he'
      linarith
    nlinarith [mul_le_mul_of_nonneg_right ht' hL.le]

private lemma farBound {L d : ℝ} {v : ℂ} (hL : 0 < L) (hv : d ≤ v.re) (A : ℂ) :
    ‖Complex.exp (-(L : ℂ) * v) * A‖ ≤ Real.exp (-d*L) * ‖A‖ := by
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im]
  nlinarith

private lemma tangent {z : ℂ} {B Z : ℂ → ℂ} (hB : AnalyticAt ℂ B z)
    (hZ : AnalyticAt ℂ Z 0) (hz : Z 0 = z)
    (hi : ∀ᶠ w in 𝓝 (0 : ℂ), (Z w - z) * B (Z w) = w) :
    deriv Z 0 = (B z)⁻¹ := by
  have h := hZ.differentiableAt.hasDerivAt
  have hb : DifferentiableAt ℂ B (Z 0) := by rw [hz]; exact hB.differentiableAt
  have hh := ((h.sub_const z).mul (hb.hasDerivAt.comp 0 h)).unique
    ((hasDerivAt_id' (0 : ℂ)).congr_of_eventuallyEq hi)
  apply eq_inv_of_mul_eq_one_left
  simpa [hz, Function.comp_def, mul_comm] using hh

private lemma deform {U : Set ℂ} {a Φ : ℂ → ℂ} {γ η : PiecewiseC1Path}
    (ha : HolomorphicOn U a) (hp : HolomorphicOn U Φ)
    (he : η.trace ⊆ U)
    (hom : ∀ f, HolomorphicOn U f → γ.integral f = η.integral f)
    (L : ℝ) (z : ℂ) :
    let A := fun t => a (η t) * deriv η.path.toFun t
    let F := fun t => Complex.exp (-(L : ℂ) * (Φ (η t) - Φ z)) * A t
    IntervalIntegrable F volume η.path.a η.path.b ∧
    γ.integral (fun x => Complex.exp (-(L : ℂ) * Φ x) * a x) =
    Complex.exp (-(L : ℂ) * Φ z) * ∫ t in η.path.a..η.path.b, F t := by
  have hca : ContinuousOn a η.trace := fun x hx => (ha.2 x (he hx)).continuousAt.continuousWithinAt
  have hcp : ContinuousOn Φ η.trace := fun x hx => (hp.2 x (he hx)).continuousAt.continuousWithinAt
  constructor
  · have h := C1Partition.parameter_integrable η.path η.partition
      (fun x => Complex.exp (-(L : ℂ) * (Φ x - Φ z)) * a x)
      ((continuousOn_const.mul (hcp.sub continuousOn_const)).cexp.mul hca)
    simpa only [mul_assoc] using h
  · rw [hom (fun x => Complex.exp (-(L : ℂ) * Φ x) * a x) ⟨ha.1, fun x hx =>
      ((hp.2 x hx).const_mul (-(L : ℂ))).cexp.mul (ha.2 x hx)⟩,
      PiecewiseC1Path.integral, C1Partition.integral_eq_intervalIntegral η.path η.partition (fun x => Complex.exp (-(L : ℂ) * Φ x) * a x)
        ((continuousOn_const.mul hcp).cexp.mul hca), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp
    rw [← mul_assoc (Complex.exp (-(L : ℂ) * Φ z)), ← Complex.exp_add]
    ring_nf

set_option maxHeartbeats 800000 in
theorem steepest : SteepestSpec := by
  intro U a Φ z B Z γ η r c ha hp _ _ _ _ hB hz hi hr hc hl hu arc gap hγ hη H hH h0 h1 hs he
  have hZ : AnalyticAt ℂ Z 0 := by
    simpa using (arc 0 ⟨by linarith, hr.le⟩).1
  have arcDeriv (t : ℝ) (h : |t| < r) : deriv η.path.toFun t = deriv Z (t : ℂ) := by
    have hz' := (arc t (abs_le.mp h.le)).1
    apply (hz'.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq _).deriv
    filter_upwards [Ioo_mem_nhds (abs_lt.mp h).1 (abs_lt.mp h).2] with u hu'
    exact (arc u (Ioo_subset_Icc_self hu')).2.1
  refine ⟨by rw [saddleAmplitude, tangent hB hZ hz hi, hz, div_eq_mul_inv],
    fun L => ⟨?_, intervalIntegral.integral_symm _ _⟩, ?_⟩
  · apply intervalIntegral.integral_congr_uIoo
    intro t ht
    rw [uIoo_of_lt (show -r < r by linarith)] at ht
    have heq := (arc t (Ioo_subset_Icc_self ht)).2.1
    dsimp [saddleAmplitude]
    rw [arcDeriv t (abs_lt.mpr ht), heq, mul_assoc]
  intro N hN
  have hom := fun f hf => HomotopyIntegrals.fixed_endpoint_integral U f hf γ η hγ hη H hH h0 h1 hs he
  let b := saddleAmplitude a Z
  have hb (t : ℝ) (ht : |t| < r) : AnalyticAt ℂ b t := by
    have ht' : t ∈ Icc (-r) r := abs_le.mp ht.le
    obtain ⟨hZt,het,_⟩ := arc t ht'
    have hU : Z t ∈ U := het ▸ hη ⟨t, Icc_subset_Icc hl hu ht', rfl⟩
    have had : DifferentiableOn ℂ a U := fun x hx => (ha.2 x hx).differentiableWithinAt
    exact ((had.analyticAt (ha.1.mem_nhds hU)).comp hZt).mul hZt.deriv
  obtain ⟨g,hg,hgc,hge,hgz,hgi,hgb⟩ := cutoff hr hb
  have hb0 : AnalyticAt ℂ b 0 := by simpa using hb 0 (by simpa)
  obtain ⟨C,hC⟩ := gaussianLine hg hgc hb0 hge N hN
  let A := fun t => a (η t) * deriv η.path.toFun t
  have hA : IntervalIntegrable A volume η.path.a η.path.b :=
    C1Partition.parameter_integrable η.path η.partition a
      (fun x hx => (ha.2 x (hη hx)).continuousAt.continuousWithinAt)
  let K := ∫ t in η.path.a..η.path.b, ‖A t‖
  let d := min c ((r/4)^2/2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨C+1, ?_⟩
  filter_upwards [absorb N K d hd, eventually_gt_atTop 0] with L hab hL
  let F := fun t => Complex.exp (-(L : ℂ) * (Φ (η t) - Φ z)) * A t
  obtain ⟨hF, hdef⟩ := deform ha hp hη hom L z
  have bound (t : ℝ) (ht : t ∈ Icc η.path.a η.path.b) :
      ‖F t - weight L t • g t‖ ≤ Real.exp (-d*L) * ‖A t‖ := by
    by_cases h : |t| < r
    · obtain ⟨hz',het,hph⟩ := arc t (abs_le.mp h.le)
      have hder := arcDeriv t h
      have hAt : A t = b t := by unfold A b saddleAmplitude; rw [hder, het]
      unfold F
      rw [hAt, het, hph]
      exact localBound hr hL (min_le_right _ _) (hgi t) (hgb t)
    · have hv : d ≤ (Φ (η t) - Φ z).re := by
        rcases (le_of_not_gt h).eq_or_lt with heq | hlt
        · obtain ⟨_,het,hph⟩ := arc t (abs_le.mp heq.ge)
          rw [het, hph, show (t : ℂ)^2 / 2 = ((t^2/2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_re]
          apply (min_le_right _ _).trans
          rw [heq]
          nlinarith [sq_abs t]
        · exact (min_le_left _ _).trans (gap t ht hlt)
      rw [hgz t (le_of_not_gt h), smul_zero, sub_zero]
      exact farBound hL hv _
  have support (t : ℝ) (ht : t ∉ Ioc η.path.a η.path.b) : g t = 0 := by
    apply hgz
    by_contra! h
    exact ht ⟨hl.trans_lt (abs_lt.mp h).1, (abs_lt.mp h).2.le.trans hu⟩
  have herr := compareIntegral η.path.ordered hA hF hg.continuous support bound
  obtain ⟨R,hR,hgauss⟩ := hC L hL
  let m := Real.sqrt (2 * Real.pi / L)
  have hm : 0 < m := by unfold m; positivity
  let J := ∫ t in η.path.a..η.path.b, F t
  let G := ∫ t, weight L t • g t
  refine ⟨R + (J-G)/(m : ℂ), ?_, ?_⟩
  · rw [add_div]
    refine (norm_add_le _ _).trans (add_le_add hR ?_)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    exact (div_le_div_of_nonneg_right herr hm.le).trans hab
  · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [hdef]
    change _ * J = _ * (m : ℂ) * (_ + (R + (J-G)/(m : ℂ)))
    rw [← add_assoc, mul_assoc, mul_add, ← hgauss, mul_div_cancel₀ _ hm']
    change _ * J = _ * (G + (J-G))
    ring
end JointExpansions.AN15
