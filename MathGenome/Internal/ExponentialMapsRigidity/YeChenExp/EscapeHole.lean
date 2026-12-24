import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.EscapeHole
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Set Function Complex MeasureTheory Metric
open scoped ENNReal

namespace YeChenExp

def rightOrbitSet : Specs.YeChenExp.EscapeHole.rightOrbitSet_type :=
  fun c => {x | ∀ j : ℕ, 40 < ((f c)^[j] x).re}

local notation "A" => (4 * Real.pi)
local notation "q" => ((40 - A)⁻¹)

private theorem escapeRadius_pos : 0 < A := by positivity

private theorem escapeGap_pos : 0 < 40 - A := by linarith [Real.pi_lt_four]

private theorem escapeFactor_pos : 0 < q := inv_pos.mpr escapeGap_pos

private theorem escapeFactor_lt_one : q < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.pi_lt_four])

private theorem escapeDisk_re {y z : ℂ} (hy : 40 < y.re) (hz : z ∈ disk y A) :
    40 - A < z.re := by
  have hd : ‖y - z‖ < A := by
    rw [norm_sub_rev]
    exact mem_ball_iff_norm.mp hz
  have h := (Complex.re_le_norm (y - z)).trans_lt hd
  rw [Complex.sub_re] at h
  linarith

private theorem logarithmicStep {c x : ℂ} (hy : 40 < (f c x).re) :
    let y := f c x
    ∃ L : ℂ → ℂ, L y = x ∧ LeftInvOn (f c) L (disk y A) ∧
      MapsTo L (disk y A) (disk x (q * A)) ∧
      (∀ z ∈ disk y A, HasDerivAt L z⁻¹ z ∧ ‖z⁻¹‖ ≤ q) := by
  let y := f c x
  let L : ℂ → ℂ := fun z => x + (Complex.log z - Complex.log y)
  have hmark : L y = x := by simp [L]
  have hball : ∀ z ∈ disk y A, 0 < z.re :=
    fun z hz => escapeGap_pos.trans (escapeDisk_re hy hz)
  have hcenter : y ∈ disk y A := Metric.mem_ball_self escapeRadius_pos
  have hne : ∀ z ∈ disk y A, z ≠ 0 := by
    intro z hz he
    simpa [he] using hball z hz
  have hderiv : ∀ z ∈ disk y A, HasDerivAt L z⁻¹ z := by
    intro z hz
    have hlog := Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (hball z hz)))
    exact (hlog.sub_const (Complex.log y)).const_add x
  have hbound : ∀ z ∈ disk y A, ‖z⁻¹‖ ≤ q := by
    intro z hz
    rw [norm_inv]
    exact inv_anti₀ escapeGap_pos ((escapeDisk_re hy hz).le.trans (Complex.re_le_norm z))
  refine ⟨L, hmark, ?_, ?_, fun z hz => ⟨hderiv z hz, hbound z hz⟩⟩
  · intro z hz
    change c * Complex.exp (x + (Complex.log z - Complex.log y)) = z
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (hne z hz),
      Complex.exp_log (hne y hcenter), ← mul_assoc]
    change y * (z / y) = z
    rw [mul_comm, div_mul_cancel₀ _ (hne y hcenter)]
  · intro z hz
    have hmv := (convex_ball y A).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hderiv w hw).hasDerivWithinAt) hbound hcenter hz
    rw [hmark] at hmv
    exact mem_ball_iff_norm.mpr
      (hmv.trans_lt (mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hz)
        escapeFactor_pos))

private theorem markedEscapeInverse {c x : ℂ} (hx : x ∈ rightOrbitSet c) (n : ℕ) :
    let y := (f c)^[n] x
    ∃ g : ℂ → ℂ,
      UnivalentOn (disk y A) g ∧ g y = x ∧
      LeftInvOn ((f c)^[n]) g (disk y A) ∧
      0 < ‖deriv g y‖ ∧ ‖deriv g y‖ ≤ q ^ n := by
  induction n with
  | zero =>
    refine ⟨id, ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩, injOn_id _⟩,
      rfl, ?_, ?_, ?_⟩
    · intro z hz
      rfl
    · simp
    · simp
  | succ n ih =>
    let y := (f c)^[n] x
    let w := f c y
    change ∃ g : ℂ → ℂ, UnivalentOn (disk ((f c)^[n.succ] x) A) g ∧ _
    rw [Function.iterate_succ_apply']
    change ∃ g : ℂ → ℂ, UnivalentOn (disk w A) g ∧ g w = x ∧
      LeftInvOn ((f c)^[n.succ]) g (disk w A) ∧
      0 < ‖deriv g w‖ ∧ ‖deriv g w‖ ≤ q ^ n.succ
    have hw : 40 < w.re := by
      simpa only [Function.iterate_succ_apply'] using hx n.succ
    obtain ⟨g, hg, hmark, hleft, hpos, hbound⟩ := ih
    obtain ⟨L, hLmark, hLleft, hLmaps, hLderiv⟩ := logarithmicStep hw
    have hmaps : MapsTo L (disk w A) (disk y A) :=
      fun z hz => Metric.ball_subset_ball
        (mul_le_of_le_one_left escapeRadius_pos.le escapeFactor_lt_one.le) (hLmaps hz)
    have hleft' : LeftInvOn ((f c)^[n.succ]) (g ∘ L) (disk w A) := by
      intro z hz
      rw [Function.iterate_succ_apply', Function.comp_apply, hleft (hmaps hz), hLleft hz]
    have hwmem : w ∈ disk w A := Metric.mem_ball_self escapeRadius_pos
    have hderiv : deriv (g ∘ L) w = deriv g y * w⁻¹ := by
      have h := (hg.1.2 (L w) (hmaps hwmem)).hasDerivAt.comp w (hLderiv w hwmem).1
      rw [hLmark] at h
      exact h.deriv
    refine ⟨g ∘ L, ⟨⟨isOpen_ball, ?_⟩, hleft'.injOn⟩, ?_, hleft', ?_, ?_⟩
    · intro z hz
      exact (hg.1.2 (L z) (hmaps hz)).comp z (hLderiv z hz).1.differentiableAt
    · change g (L (f c y)) = x
      rw [hLmark]
      exact hmark
    · rw [hderiv, norm_mul]
      have hwne : w ≠ 0 := by
        intro he
        have hre : w.re = 0 := by simp [he]
        linarith
      exact mul_pos hpos (norm_pos_iff.mpr (inv_ne_zero hwne))
    · rw [hderiv, norm_mul, pow_succ]
      exact mul_le_mul hbound (hLderiv w hwmem).2 (norm_nonneg _) (pow_nonneg escapeFactor_pos.le _)

private theorem negativeDisk {c : ℂ} (hc : c ≠ 0) (y : ℂ) :
    ∃ θ : ℝ, θ ∈ Icc (-Real.pi) Real.pi ∧
      disk (y + (θ : ℂ) * I) 1 ⊆ disk y (A / 2) ∧
      ∀ z ∈ disk (y + (θ : ℂ) * I) 1, (f c z).re < 0 := by
  let u : ℂ := -(‖f c y‖ : ℂ) / f c y
  let θ : ℝ := arg u
  let b : ℂ := y + (θ : ℂ) * I
  have hyne := f_ne_zero hc y
  have hypos := norm_pos_iff.mpr hyne
  have hu : ‖u‖ = 1 := by
    simp [u, Complex.norm_real, hypos.ne']
  have hphase : Complex.exp ((θ : ℂ) * I) = u := by
    simpa [θ, hu] using Complex.norm_mul_exp_arg_mul_I u
  have hcenter : f c b = -(‖f c y‖ : ℂ) := by
    unfold b f
    rw [Complex.exp_add, ← mul_assoc, hphase]
    change f c y * u = _
    rw [mul_comm]
    exact div_mul_cancel₀ _ hyne
  refine ⟨θ, abs_le.mp (abs_arg_le_pi u), ?_, ?_⟩
  · intro z hz
    have hb : ‖b - y‖ ≤ Real.pi := by
      simpa [b, norm_mul, Complex.norm_real, θ] using abs_arg_le_pi u
    apply mem_ball_iff_norm.mpr
    calc
      ‖z - y‖ ≤ ‖z - b‖ + ‖b - y‖ := norm_sub_le_norm_sub_add_norm_sub z b y
      _ < A / 2 := by linarith [mem_ball_iff_norm.mp hz, Real.pi_gt_three]
  · intro z hz
    have him : |(z - b).im| < 1 :=
      (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.mp hz)
    have hcos : 0 < Real.cos (z - b).im := by
      apply Real.cos_pos_of_mem_Ioo
      exact abs_lt.mp (him.trans (by linarith [Real.pi_gt_three]))
    have hfactor : f c z = f c b * Complex.exp (z - b) := by
      unfold f
      rw [mul_assoc, ← Complex.exp_add, add_sub_cancel]
    rw [hfactor, hcenter, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
    exact neg_neg_of_pos (mul_pos hypos (mul_pos (Real.exp_pos _) hcos))

private theorem escapeHalfDisk {g : ℂ → ℂ} {y x : ℂ}
    (hg : UnivalentOn (disk y A) g) (hmark : g y = x) (ht : 0 < ‖deriv g y‖)
    {z : ℂ} (hz : z ∈ disk y (A / 2)) :
    (4 / 27 : ℝ) * ‖deriv g y‖ ≤ ‖deriv g z‖ ∧
      g z ∈ disk x (2 * A * ‖deriv g y‖) := by
  let s : ℂ := (A : ℝ)
  let p : ℂ → ℂ := fun w => y + s * w
  let d := s * deriv g y
  let H : ℂ → ℂ := fun w => (g (p w) - x) / d
  have hs : ‖s‖ = A := by simp [s, Complex.norm_real]
  have hsne : s ≠ 0 := norm_pos_iff.mp (by rw [hs]; exact escapeRadius_pos)
  have hgne : deriv g y ≠ 0 := norm_pos_iff.mp ht
  have hmaps : MapsTo p unitDisk (disk y A) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by
      change w ∈ Metric.ball 0 1 at hw
      simpa [Metric.mem_ball, dist_zero_right] using hw
    apply mem_ball_iff_norm.mpr
    simpa [p, norm_mul, hs] using mul_lt_mul_of_pos_left hw' escapeRadius_pos
  have hp (w : ℂ) : HasDerivAt p s w :=
    (hasDerivAt_const_mul s).const_add y
  have hH (w : ℂ) (hw : w ∈ unitDisk) :
      HasDerivAt H (deriv g (p w) / deriv g y) w := by
    have h := (((hg.1.2 (p w) (hmaps hw)).hasDerivAt.comp w (hp w)).sub_const x).div_const d
    have hcoef : deriv g (p w) * s / d = deriv g (p w) / deriv g y := by
      dsimp only [d]
      field_simp [hsne, hgne]
    rwa [hcoef] at h
  have hp0 : p 0 = y := by simp [p]
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hnorm0 : H 0 = 0 := by simp [H, hp0, hmark]
  have hnorm1 : deriv H 0 = 1 := by
    rw [(hH 0 hzero).deriv, hp0, div_self hgne]
  have hHU : UnivalentOn unitDisk H := by
    refine ⟨⟨isOpen_ball, fun w hw => (hH w hw).differentiableAt⟩, ?_⟩
    intro v hv w hw he
    have hdne : d ≠ 0 := mul_ne_zero hsne hgne
    have he' : g (p v) = g (p w) := sub_left_injective (mul_right_cancel₀ hdne ((div_eq_div_iff hdne hdne).mp he))
    have hp' := hg.2 (hmaps hv) (hmaps hw) he'
    exact mul_left_cancel₀ hsne (add_left_cancel hp')
  let w := (z - y) / s
  have hpw : p w = z := by
    dsimp [p, w]
    rw [mul_comm s, div_mul_cancel₀ _ hsne, add_sub_cancel]
  have hwlt : ‖w‖ < 1 / 2 := by
    dsimp [w]
    rw [norm_div, hs, div_lt_iff₀ escapeRadius_pos]
    linarith [mem_ball_iff_norm.mp hz]
  have hw : w ∈ unitDisk := by
    change w ∈ Metric.ball 0 1
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hdist := (koebe_distortion H hHU hnorm0 hnorm1 w hw).1
  have hgrowth := (koebe_growth H hHU hnorm0 hnorm1 w hw).2
  rw [show ‖deriv H w‖ = ‖deriv g z‖ / ‖deriv g y‖ by
    rw [(hH w hw).deriv, hpw, norm_div]] at hdist
  constructor
  · apply (le_div_iff₀ ht).mp
    refine le_trans ?_ hdist
    calc
      (4 / 27 : ℝ) = (1 - 1 / 2) / (1 + 1 / 2) ^ 3 := by norm_num
      _ ≤ (1 - ‖w‖) / (1 + ‖w‖) ^ 3 := by
        gcongr
        linarith [norm_nonneg w]
  · have hlt : ‖w‖ / (1 - ‖w‖) ^ 2 < 2 := by
      apply (div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - ‖w‖))).mpr
      have hsq : (1 / 2 : ℝ)^2 ≤ (1 - ‖w‖)^2 := by
        gcongr
        linarith
      linarith
    have hupper := hgrowth.trans_lt hlt
    have hdpos : 0 < A * ‖deriv g y‖ := mul_pos escapeRadius_pos ht
    rw [show ‖H w‖ = ‖g z - x‖ / (A * ‖deriv g y‖) by
      simp only [H, hpw, norm_div, d, norm_mul, hs]] at hupper
    apply mem_ball_iff_norm.mpr
    simpa only [mul_assoc] using (div_lt_iff₀ hdpos).mp hupper

private theorem escapeImageArea {g : ℂ → ℂ} {y b : ℂ}
    (hg : UnivalentOn (disk y A) g) (hsub : disk b 1 ⊆ disk y A)
    (hlower : ∀ z ∈ disk b 1, (4 / 27 : ℝ) * ‖deriv g y‖ ≤ ‖deriv g z‖) :
    ENNReal.ofReal (Real.pi * (4 / 27 : ℝ)^2 * ‖deriv g y‖^2) ≤ planeArea (g '' disk b 1) := by
  have hmeas : MeasurableSet (disk b 1) := isOpen_ball.measurableSet
  have hchange := conformal_change (disk y A) (disk b 1) g hg.1 hsub
    hmeas.nullMeasurableSet (hg.2.mono hsub) (fun _ => 1)
  simp only [mul_one, lintegral_one, Measure.restrict_apply_univ] at hchange
  rw [hchange]
  have hl := setLIntegral_mono' (μ := planeArea) hmeas (fun z hz =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (by positivity : 0 ≤ (4 / 27 : ℝ) * ‖deriv g y‖) (hlower z hz) 2))
  refine le_trans ?_ hl
  rw [lintegral_const, Measure.restrict_apply_univ]
  change _ ≤ ENNReal.ofReal (((4 / 27 : ℝ) * ‖deriv g y‖)^2) * volume (Metric.ball b 1)
  rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

theorem escape_hole : Specs.YeChenExp.EscapeHole.escape_hole_type := by
  intro c hc x hx n
  change x ∈ rightOrbitSet c at hx
  let y := (f c)^[n] x
  obtain ⟨g, hg, hmark, hleft, htpos, htbound⟩ := markedEscapeInverse hx n
  refine ⟨g, hg, hmark, hleft, htpos, htbound, ?_⟩
  obtain ⟨θ, hθ, hsub, hneg⟩ := negativeDisk hc y
  let B := disk (y + (θ : ℂ) * I) 1
  have hhalf (z : ℂ) (hz : z ∈ B) := escapeHalfDisk hg hmark htpos (hsub hz)
  refine ⟨θ, hθ, hsub, hneg, ?_, escapeImageArea hg ?_ (fun z hz => (hhalf z hz).1)⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hhalf z hz).2, ?_⟩
    intro hX
    change g z ∈ rightOrbitSet c at hX
    have hnext := hX n.succ
    have hzA := Metric.ball_subset_ball (by linarith [escapeRadius_pos] : A / 2 ≤ A) (hsub hz)
    rw [Function.iterate_succ_apply', hleft hzA] at hnext
    linarith [hneg z hz]
  · exact hsub.trans (Metric.ball_subset_ball (by linarith [escapeRadius_pos]))

end YeChenExp
