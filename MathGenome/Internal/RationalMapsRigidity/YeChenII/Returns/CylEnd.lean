import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.CylEnd
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndSign
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Carry
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Set Filter Metric Complex
open scoped Topology Interval

namespace YeChenII

open RtCylDataSpec RtEndSignSpec CylEndSpec
open RtTwoSpec (returnNumerator returnDenominator)
open DiskSpec (sphereFinite finiteChart)

open private end_neBot end_eventually_mem end_punctured interior_withEnds
  end_slope finiteIterate_analytic finiteIterate_fixed finiteIterate_multiplier displacement_derivative
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndSign
open private numerator_mul_gcd cross_mul_returnTimes from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Carry

private theorem re_pos_of_near_one {z : ℂ} (h : ‖z - 1‖ < 1) : 0 < z.re := by
  have hb := (abs_le.mp (abs_re_le_norm (z - 1))).1
  simp only [sub_re, one_re] at hb
  linarith

private theorem log_div_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    log (z / w) = log z - log w := by
  have hz' := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hw' := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have hzb : z ≠ 0 := by rintro rfl; simp at hz
  have hwb : w ≠ 0 := by rintro rfl; simp at hw
  -- The difference of two arguments from the right half-plane is in (-π, π).
  have h := log_exp (x := log z - log w) (by rw [sub_im, log_im, log_im]; linarith)
    (by rw [sub_im, log_im, log_im]; linarith)
  rwa [exp_sub, exp_log hzb, exp_log hwb] at h

private theorem end_multiplier_power (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (he : CylinderInfiniteEnds r C) (hs : C.heights.infinite s) :
    (1 + endGamma r C s) ^ returnDenominator r.h r.k =
      endLambda r C s ^ returnNumerator r.h r.k := by
  obtain ⟨-, hF, hG⟩ := he s hs
  have hder : 1 + endGamma r C s = deriv (r.finiteIterate r.k) (C.endPoint s) := by
    change 1 + deriv r.displacement _ = _
    rw [displacement_derivative r hG]
    ring
  rw [hder, finiteIterate_multiplier r hG]
  unfold endLambda
  rw [finiteIterate_multiplier r hF, ← multiplier_power _ _ _ _ hG,
    ← multiplier_power _ _ _ _ hF]
  rw [cross_mul_returnTimes r.h r.k]

private theorem displacement_sign {s : CylinderEnd} {m q : ℕ} {A γ lam : ℂ}
    (hm : 0 < m) (hmq : m < q) (hA : ‖A‖ < 1)
    (hs : 0 < endDirection s * γ.im)
    (hlam : 1 ≤ ‖lam‖) (hne : lam ≠ 1)
    (hpow : (1 + γ) ^ q = lam ^ m)
    (hlog : log lam = A * log (1 + γ)) :
    A ≠ 0 ∧ endDirection s * A.im ≤ 0 := by
  have hlnz : lam ≠ 0 := by rintro rfl; norm_num at hlam
  have hci : 0 < endDirection s * (log (1 + γ)).im := by
    rw [log_im]
    cases s with
    | lower =>
      simp only [endDirection, neg_one_mul, Left.neg_pos_iff] at hs ⊢
      exact arg_neg_iff.mpr (by simpa using hs)
    | upper =>
      simp only [endDirection, one_mul] at hs ⊢
      apply lt_of_le_of_ne (arg_nonneg_iff.mpr (by simpa using hs.le))
      intro h
      have hz := (arg_eq_zero_iff.mp h.symm).2
      simp at hz
      linarith
  refine ⟨?_, ?_⟩
  · rintro rfl
    apply hne
    have h := congrArg exp hlog
    simpa [exp_log hlnz] using h
  -- The real parts of the logarithms already suffice for the sign.
  have hp := congrArg (fun z : ℂ => Real.log ‖z‖) hpow
  simp only [norm_pow, Real.log_pow, ← log_re] at hp
  have hq : (0 : ℝ) < q := by exact_mod_cast hm.trans hmq
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmq' : (m : ℝ) < q := by exact_mod_cast hmq
  have hr : 0 ≤ (log (1 + γ)).re := by
    have hl : 0 ≤ (log lam).re := by rw [log_re]; exact Real.log_nonneg hlam
    apply nonneg_of_mul_nonneg_right _ hq
    rw [hp]
    exact mul_nonneg hm'.le hl
  have hreal : A.re < 1 := (le_abs_self _).trans_lt ((abs_re_le_norm _).trans_lt hA)
  have hcoef : 0 ≤ (q : ℝ) - m * A.re := by nlinarith
  have he := congrArg Complex.re hlog
  simp only [mul_re] at he
  have hneg : (m : ℝ) * (A.im * (log (1 + γ)).im) ≤ 0 := by
    have h := mul_nonneg hcoef hr
    nlinarith only [h, hp, he, congrArg (fun x : ℝ => (m : ℝ) * x) he]
  have hneg' : A.im * (log (1 + γ)).im ≤ 0 :=
    nonpos_of_mul_nonpos_right hneg hm'
  apply nonpos_of_mul_nonpos_right _ hci
  cases s <;> simpa [endDirection, neg_mul, mul_neg, mul_comm] using hneg'

private theorem end_halfPlane (C : CylinderData) (s : CylinderEnd)
    (h0 : 0 ∈ C.heights.interior) (hs : C.heights.infinite s) :
    RtEndChartSpec.strip (upperEnd s) 0 none ⊆ C.heights.strip 4 := by
  intro z hz
  change C.heights.lower < ((z.im + 4 : ℝ) : EReal) ∧
    ((z.im - 4 : ℝ) : EReal) < C.heights.upper
  cases s with
  | lower =>
    change C.heights.lower = ⊥ at hs
    have h : 0 < -z.im := hz.1
    exact ⟨hs ▸ EReal.bot_lt_coe _, (EReal.coe_lt_coe_iff.mpr (by linarith : z.im - 4 < 0)).trans h0.2⟩
  | upper =>
    change C.heights.upper = ⊤ at hs
    have h : 0 < z.im := hz.1
    exact ⟨h0.1.trans (EReal.coe_lt_coe_iff.mpr (by linarith : 0 < z.im + 4)), hs ▸ EReal.coe_lt_top _⟩

private theorem displacement_limit (C : CylinderData) (s : CylinderEnd)
    (h0 : 0 ∈ C.heights.interior) (hs : C.heights.infinite s)
    (hl : CylinderLiftOnStrip C) :
    ∃ A : ℂ, Tendsto C.Δ (comap (RtEndChartSpec.height (upperEnd s)) atTop) (𝓝 A) := by
  have hsub := end_halfPlane C s h0 hs
  obtain ⟨g, -, -, ht, -⟩ := periodicEndRemovable (upperEnd s) 0 C.Δ
    (by
      intro z hz
      have h := (hl.1.2 z (hsub hz)).sub (differentiableAt_id (𝕜 := ℂ) (x := z))
      have heq : C.lift - id = C.Δ := by
        ext w
        change w + C.Δ w - w = C.Δ w
        ring
      rw [heq] at h
      exact h.differentiableWithinAt)
    (fun z hz => hl.2.1 z (hsub hz))
    ⟨2 * C.τ, fun z hz => hl.2.2 z (hsub hz)⟩
  exact ⟨g 0, ht⟩


private theorem segment_integral {B P : ℂ → ℂ} {x d : ℂ}
    (hP : ∀ z ∈ ball (0 : ℂ) 5, HasDerivAt P (B z) z)
    (hB : ContinuousOn B (ball (0 : ℂ) 5))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + (t : ℂ) * d ∈ ball (0 : ℂ) 5) :
    (∫ t in (0 : ℝ)..1, B (x + (t : ℂ) * d) * d) = P (x + d) - P x := by
  have hc : ContinuousOn (fun t : ℝ => B (x + (t : ℂ) * d) * d) (Icc 0 1) :=
    (hB.comp (by fun_prop) hseg).mul continuousOn_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => P (x + (t : ℂ) * d)) (f' := fun t => B (x + (t : ℂ) * d) * d)
    (a := 0) (b := 1) (by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hd := (hP _ (hseg _ ht)).comp (t : ℂ)
        (((hasDerivAt_id (t : ℂ)).mul_const d).const_add x)
      simpa only [id, one_mul, Function.comp_def] using hd.comp_ofReal)
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simpa using h

private theorem norm_line {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (d : ℂ) :
    ‖(t : ℂ) * d‖ ≤ ‖d‖ := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

private theorem parallelogram {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B (ball (0 : ℂ) 5))
    (A : ℂ) (hA : ‖A‖ ≤ 1) :
    (∫ t : ℝ in 0..1, B ((t : ℂ) + A) - B (t : ℂ)) =
      (∫ t : ℝ in 0..1, (B ((t : ℂ) * A + 1) - B ((t : ℂ) * A)) * A) := by
  obtain ⟨P, hP⟩ := hB.isExactOn_ball
  have hseg (x d : ℂ) (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      ∀ t ∈ Icc (0 : ℝ) 1, x + (t : ℂ) * d ∈ ball (0 : ℂ) 5 := by
    intro t ht
    rw [mem_ball_zero_iff]
    have hle := (norm_add_le x ((t : ℂ) * d)).trans (add_le_add hx ((norm_line ht d).trans hd))
    linarith
  have hi (x d : ℂ) (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      IntervalIntegrable (fun t : ℝ => B (x + (t : ℂ) * d) * d) MeasureTheory.volume 0 1 :=
    ((hB.continuousOn.comp (by fun_prop) (hseg x d hx hd)).mul
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have he (x d : ℂ) (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 1) :=
    segment_integral hP hB.continuousOn (hseg x d hx hd)
  have h1 := he A 1 hA (by simp)
  have h2 := he 0 1 (by simp) (by simp)
  have h3 := he 1 A (by simp) hA
  have h4 := he 0 A (by simp) hA
  have hi1 := hi A 1 hA (by simp)
  have hi2 := hi 0 1 (by simp) (by simp)
  have hi3 := hi 1 A (by simp) hA
  have hi4 := hi 0 A (by simp) hA
  simp only [mul_one, zero_add] at h1 h2 h4 hi1 hi2 hi4
  simp_rw [sub_mul]
  simp only [add_comm (↑_ : ℂ) A, add_comm (_ * A) (1 : ℂ)]
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_sub hi3 hi4,
    h1, h2, h3, h4, add_comm A 1]
  abel

private theorem interval_limit {ι : Type*} {l : Filter ι} {B : ι → ℝ → ℂ} {c : ℂ}
    (hi : ∀ᶠ y in l, ContinuousOn (B y) (Icc 0 1))
    (h : Tendsto (fun z : ι × ℝ => B z.1 z.2) (l ×ˢ 𝓟 (Icc 0 1)) (𝓝 c)) :
    Tendsto (fun y => ∫ t in (0 : ℝ)..1, B y t) l (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hb := eventually_prod_principal_iff.mp (Metric.tendsto_nhds.mp h (ε / 2) (by positivity))
  filter_upwards [hi, hb] with y hy hby
  have hc : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hconst : (∫ _t : ℝ in 0..1, c) = c := by simp
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => B y t - c) (a := 0) (b := 1) (C := ε / 2) (by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
      exact (by simpa [dist_eq_norm] using (hby t ht').le))
  rw [intervalIntegral.integral_sub (hy.intervalIntegrable_of_Icc zero_le_one) hc, hconst] at hle
  simp only [dist_eq_norm, sub_zero, abs_one, mul_one] at hle ⊢
  linarith

private def windowRatio (C : CylinderData) (s : CylinderEnd) (y : ℝ) (u : ℂ) : ℂ :=
  (C.W (C.graph y + u) - C.endPoint s) / (C.center y - C.endPoint s)

private def windowLog (C : CylinderData) (s : CylinderEnd) (y : ℝ) (u : ℂ) : ℂ :=
  log (windowRatio C s y u)

private theorem end_window (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hw : CylinderWindowsOn C 8) (hv : CylinderWindowValueBound r C 8 1)
    (hd : CylinderWindowDerivativeBound r C 8 1)
    {y : ℝ} (hy : y ∈ C.heights.withEnds) (hstep : C.step r y ≠ 0)
    (hp : C.center y - C.endPoint s ≠ 0)
    (hr : ‖C.step r y / (C.center y - C.endPoint s)‖ < 1 / 20) :
    let Q := windowRatio C s y
    let B := windowLog C s y
    (∀ u ∈ ball (0 : ℂ) 5, ‖Q u - 1‖ < 1 / 2) ∧
    (∀ u ∈ ball (0 : ℂ) 5, DifferentiableAt ℂ B u) ∧
    ∀ u v, u ∈ ball (0 : ℂ) 5 → v ∈ ball (0 : ℂ) 5 →
      ‖B v - B u‖ ≤ ‖v - u‖ := by
  let Q := windowRatio C s y
  let B := windowLog C s y
  have hm (u : ℂ) (hu : u ∈ ball (0 : ℂ) 5) : u ∈ closedBall (0 : ℂ) 8 := by
    rw [mem_ball_zero_iff] at hu
    rw [mem_closedBall_zero_iff]
    linarith
  have hsmall (u : ℂ) (hu : u ∈ ball (0 : ℂ) 5) : ‖Q u - 1‖ < 1 / 2 := by
    have hvu := hv y hy u (hm u hu)
    let v := C.inverseChart r y (C.W (C.graph y + u))
    change ‖v - u‖ ≤ 1 at hvu
    have hveu : ‖v‖ ≤ 6 := by
      rw [mem_ball_zero_iff] at hu
      have := norm_add_le (v - u) u
      rw [sub_add_cancel] at this
      linarith
    have hfac : Q u - 1 = v * (C.step r y / (C.center y - C.endPoint s)) := by
      dsimp [Q, v, windowRatio, CylinderData.inverseChart]
      field_simp
      ring
    rw [hfac, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right hveu (norm_nonneg (C.step r y / (C.center y - C.endPoint s)))]
  have hD (u : ℂ) (hu : u ∈ ball (0 : ℂ) 5) :
      HasDerivAt Q (deriv C.W (C.graph y + u) / (C.center y - C.endPoint s)) u := by
    have hp' : C.graph y + u ∈ C.windowDomain := (hw.2 y hy).1 (by
      simpa [dist_eq_norm, mem_closedBall] using hm u hu)
    have hh := (hw.1.2 _ hp').hasDerivAt.comp u ((hasDerivAt_id u).const_add (C.graph y))
    unfold Q windowRatio
    simpa only [mul_one, Function.comp_def, id] using
      (hh.sub_const (C.endPoint s)).div_const (C.center y - C.endPoint s)
  have hBD (u : ℂ) (hu : u ∈ ball (0 : ℂ) 5) :
      HasDerivAt B ((deriv C.W (C.graph y + u) / (C.center y - C.endPoint s)) / Q u) u :=
    (hD u hu).clog (Or.inl (re_pos_of_near_one ((hsmall u hu).trans (by norm_num))))
  refine ⟨hsmall, fun u hu => (hBD u hu).differentiableAt, ?_⟩
  intro u v hu hv
  rw [← one_mul ‖v - u‖]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hBD x hx).differentiableAt) _ (convex_ball _ _) hu hv
  intro x hx
  rw [(hBD x hx).deriv, norm_div]
  have hQ : 1 / 2 < ‖Q x‖ := by
    have h := norm_sub_le (Q x) (Q x - 1)
    rw [sub_sub_cancel, norm_one] at h
    linarith [hsmall x hx]
  have hWx := hd y hy x (hm x hx)
  have hDnorm : ‖deriv C.W (C.graph y + x) / C.step r y‖ ≤ 2 := by
    have h := norm_add_le (deriv C.W (C.graph y + x) / C.step r y - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hfac : deriv C.W (C.graph y + x) / (C.center y - C.endPoint s) =
      (deriv C.W (C.graph y + x) / C.step r y) *
        (C.step r y / (C.center y - C.endPoint s)) := by
    field_simp
  rw [hfac, norm_mul, div_le_one (by linarith : 0 < ‖Q x‖)]
  have := mul_le_mul_of_nonneg_right hDnorm (norm_nonneg (C.step r y / (C.center y - C.endPoint s)))
  linarith

private theorem end_graph_tendsto (C : CylinderData) (s : CylinderEnd) {R : ℝ} :
    Tendsto (fun z : ℝ × ℂ => C.graph z.1 + z.2)
      (C.heights.atInfiniteEnd s ×ˢ 𝓟 (closedBall 0 R))
      (comap (RtEndChartSpec.height (upperEnd s)) atTop) := by
  apply tendsto_comap_iff.mpr
  apply Filter.tendsto_atTop.mpr
  intro a
  apply eventually_prod_principal_iff.mpr
  have hbound (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) : |u.im| ≤ R :=
    (abs_im_le_norm u).trans (mem_closedBall_zero_iff.mp hu)
  cases s with
  | lower =>
    have hy : ∀ᶠ y in C.heights.atInfiniteEnd .lower, y ≤ -(a + R) :=
      (eventually_le_atBot _).filter_mono inf_le_left
    filter_upwards [hy] with y hy u hu
    have hb := (abs_le.mp (hbound u hu)).2
    change a ≤ -(C.graph y + u).im
    simp [CylinderData.graph, add_im, mul_im]
    linarith
  | upper =>
    have hy : ∀ᶠ y in C.heights.atInfiniteEnd .upper, a + R ≤ y :=
      (eventually_ge_atTop _).filter_mono inf_le_left
    filter_upwards [hy] with y hy u hu
    have hb := (abs_le.mp (hbound u hu)).1
    change a ≤ (C.graph y + u).im
    simp [CylinderData.graph, add_im, mul_im]
    linarith

private theorem end_log_identity (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hg : CylinderGraph r C) (he : CylinderInfiniteEnds r C) (hs : C.heights.infinite s)
    (hw : CylinderWindowsOn C 8) (hv : CylinderWindowValueBound r C 8 1)
    (hd : CylinderWindowDerivativeBound r C 8 1) (hl : CylinderLiftOnStrip C)
    (heq : CylinderLiftEquations r C)
    (hγ : ‖endGamma r C s‖ < 1 / 40) (hLam : ‖endLambda r C s - 1‖ < 1)
    (hτ : 2 * C.τ < 1)
    {A : ℂ} (hA : Tendsto C.Δ (comap (RtEndChartSpec.height (upperEnd s)) atTop) (𝓝 A)) :
    ‖A‖ ≤ 2 * C.τ ∧ log (endLambda r C s) = A * log (1 + endGamma r C s) := by
  let p := C.endPoint s
  let l := C.heights.atInfiniteEnd s
  let K := closedBall (0 : ℂ) 2
  -- Limits on this product filter are uniform in the window parameter.
  let L := l ×ˢ 𝓟 K
  let B := windowLog C s
  let Q := windowRatio C s
  let Z (v : ℝ × ℂ) := C.W (C.graph v.1 + v.2)
  let D (v : ℝ × ℂ) := C.Δ (C.graph v.1 + v.2)
  let : l.NeBot := end_neBot C.heights s hg.2.1 hs
  let : L.NeBot := by
    have : (𝓟 K).NeBot := principal_neBot_iff.mpr ⟨0, by simp [K]⟩
    infer_instance
  obtain ⟨hc, hF, hG⟩ := he s hs
  have hcp := end_punctured r C s hg he hs
  have hslope := end_slope r C s hcp hG
  rw [← displacement_derivative r hG] at hslope
  have hsmall : ∀ᶠ y in l, ‖C.step r y / (C.center y - p)‖ < 1 / 20 :=
    hslope.norm.eventually (gt_mem_nhds (hγ.trans (by norm_num)))
  have hgood : ∀ᶠ y in l, y ∈ C.heights.withEnds ∧ C.center y - p ≠ 0 ∧
      (∀ u ∈ ball (0 : ℂ) 5, ‖Q y u - 1‖ < 1 / 2) ∧
      (∀ u ∈ ball (0 : ℂ) 5, DifferentiableAt ℂ (B y) u) ∧
      ∀ u v, u ∈ ball (0 : ℂ) 5 → v ∈ ball (0 : ℂ) 5 →
        ‖B y v - B y u‖ ≤ ‖v - u‖ := by
    have hn := hcp.eventually (self_mem_nhdsWithin : {p}ᶜ ∈ 𝓝[≠] p)
    filter_upwards [end_eventually_mem C.heights s, hsmall, hn] with y hy hsm hn
    have hy' := interior_withEnds hy
    have hp' : C.center y - p ≠ 0 := sub_ne_zero.mpr hn
    have hstep := (hg.2.2.2.2.2.2.2.2.2.2.2.2 y hy').2.2
    exact ⟨hy', hp', end_window r C s hw hv hd hy' hstep hp' hsm⟩
  have hD : Tendsto D L (𝓝 A) := hA.comp (end_graph_tendsto C s)
  have hball {u : ℂ} (hu : u ∈ K) : u ∈ ball (0 : ℂ) 5 := by
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt (by norm_num))
  have hgraphDist (y : ℝ) (u : ℂ) (hu : u ∈ K) :
      C.graph y + u ∈ ball (C.graph y) 4 := by
    simpa [mem_ball, dist_eq_norm] using
      ((mem_closedBall_zero_iff.mp hu).trans_lt (by norm_num : (2 : ℝ) < 4))
  have hDbd : ∀ᶠ v in L, ‖D v‖ ≤ 2 * C.τ := by
    apply eventually_prod_principal_iff.mpr
    filter_upwards [hgood] with y hy u hu
    exact hl.2.2 _ (heq.2 y hy.1 _ (hgraphDist y u hu)).1
  have hAbd : ‖A‖ ≤ 2 * C.τ := le_of_tendsto hD.norm hDbd
  refine ⟨hAbd, ?_⟩
  have hshift {d u : ℂ} (hu : u ∈ K) (hd : ‖d‖ ≤ 1) : u + d ∈ ball (0 : ℂ) 5 := by
    apply mem_ball_zero_iff.mpr
    have := (norm_add_le u d).trans (add_le_add (mem_closedBall_zero_iff.mp hu) hd)
    linarith
  have hcenter : Tendsto (fun v : ℝ × ℂ => C.center v.1) L (𝓝 p) :=
    hc.comp tendsto_fst
  have hZ : Tendsto Z L (𝓝[≠] p) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · have hnorm : Tendsto (fun v => ‖Z v - p‖) L (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (show Tendsto (fun v => 2 * ‖C.center v.1 - p‖) L (𝓝 0) by
            simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul ((hcenter.sub_const p).norm))
        · apply eventually_prod_principal_iff.mpr
          filter_upwards [hgood] with y hy u hu
          have hfac : Z (y, u) - p = Q y u * (C.center y - p) :=
            (div_mul_cancel₀ _ hy.2.1).symm
          have hle := norm_add_le (Q y u - 1) 1
          rw [sub_add_cancel, norm_one] at hle
          have hQ := hy.2.2.1 u (hball hu)
          rw [hfac, norm_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_eq_norm] using hnorm)
    · apply eventually_prod_principal_iff.mpr
      filter_upwards [hgood] with y hy u hu
      have hpos := re_pos_of_near_one ((hy.2.2.1 u (hball hu)).trans (by norm_num))
      change Z (y, u) ≠ p
      intro h
      have hzero : Q y u = 0 := by change (Z (y, u) - p) / _ = 0; rw [h, sub_self, zero_div]
      rw [hzero, zero_re] at hpos
      exact (lt_irrefl 0) hpos
  have hgap (a : ℕ) (ha : r.iterate a p = sphereFinite p)
      (hslit : deriv (r.finiteIterate a) p ∈ slitPlane)
      (b : ℝ × ℂ → ℂ)
      (hb : ∀ᶠ v in L, ‖b v‖ ≤ 1)
      (hconj : ∀ᶠ v in L, r.iterate a (Z v) =
        sphereFinite (C.W (C.graph v.1 + (v.2 + b v)))) :
      Tendsto (fun v => B v.1 (v.2 + b v) - B v.1 v.2) L
        (𝓝 (log (deriv (r.finiteIterate a) p))) := by
    have hsrc : r.iterate a p ∈ finiteChart.source := ha ▸ OnePoint.coe_ne_infty p
    have hder := (finiteIterate_analytic r a p hsrc).differentiableAt.hasDerivAt
    have hlim := (hder.tendsto_slope.comp hZ)
    have hlim' : Tendsto (fun v => (r.finiteIterate a (Z v) - p) / (Z v - p)) L
        (𝓝 (deriv (r.finiteIterate a) p)) := by
      simpa [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul,
        finiteIterate_fixed r ha] using hlim
    refine (hlim'.clog hslit).congr' ?_
    have hgb : ∀ᶠ v in L, v.2 ∈ K ∧ C.center v.1 - p ≠ 0 ∧
        ∀ u ∈ ball (0 : ℂ) 5, ‖Q v.1 u - 1‖ < 1 / 2 := by
      apply eventually_prod_principal_iff.mpr
      filter_upwards [hgood] with y hy u hu
      exact ⟨hu, hy.2.1, hy.2.2.1⟩
    filter_upwards [hgb, hb, hconj] with v hv hb hvconj
    have hpos₁ := re_pos_of_near_one ((hv.2.2 _ (hshift hv.1 hb)).trans (by norm_num))
    have hpos₀ := re_pos_of_near_one ((hv.2.2 _ (hball hv.1)).trans (by norm_num))
    have hfinite : r.finiteIterate a (Z v) = C.W (C.graph v.1 + (v.2 + b v)) := by
      change finiteChart (r.iterate a (Z v)) = _
      rw [hvconj]
      rfl
    rw [hfinite]
    change log ((C.W (C.graph v.1 + (v.2 + b v)) - p) / (Z v - p)) =
      log (Q v.1 (v.2 + b v)) - log (Q v.1 v.2)
    rw [← log_div_of_re_pos hpos₁ hpos₀]
    congr 1
    dsimp [Q, windowRatio, Z]
    rw [div_div_div_cancel_right₀ hv.2.1]
  have hGder : deriv (r.finiteIterate r.k) p = 1 + endGamma r C s := by
    change _ = 1 + deriv r.displacement p
    rw [displacement_derivative r hG]
    ring
  have hGlim := hgap r.k hG (by
      rw [hGder]
      exact Or.inl (re_pos_of_near_one (by simpa using hγ.trans (by norm_num : (1 : ℝ) / 40 < 1))))
    (fun _ => 1) (by simp) (by
      apply eventually_prod_principal_iff.mpr
      filter_upwards [hgood] with y hy u hu
      simpa only [Z, add_assoc] using (heq.1 y hy.1 _ (hgraphDist y u hu)).2.2)
  rw [hGder] at hGlim
  have hFlim := hgap r.h hF (Or.inl (re_pos_of_near_one hLam)) D
    (hDbd.mono fun _ h => h.trans hτ.le) (by
      apply eventually_prod_principal_iff.mpr
      filter_upwards [hgood] with y hy u hu
      simpa only [Z, D, CylinderData.lift, add_assoc] using
        (heq.2 y hy.1 _ (hgraphDist y u hu)).2.2.2.1)
  -- Replace the long-return shift by the constant end displacement.
  have herror : Tendsto (fun v => B v.1 (v.2 + A) - B v.1 (v.2 + D v)) L (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (g := fun v => ‖A - D v‖) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
    · have hh := eventually_prod_principal_iff.mp hDbd
      apply eventually_prod_principal_iff.mpr
      filter_upwards [hgood, hh] with y hy hDy u hu
      simpa [dist_eq_norm] using
        hy.2.2.2.2 _ _ (hshift hu ((hDy u hu).trans hτ.le)) (hshift hu (hAbd.trans hτ.le))
    · simpa using ((tendsto_const_nhds (x := A)).sub hD).norm
  have hAlim : Tendsto (fun v => B v.1 (v.2 + A) - B v.1 v.2) L
      (𝓝 (log (endLambda r C s))) := by
    have hsum := herror.add hFlim
    rw [zero_add] at hsum
    exact hsum.congr fun v => sub_add_sub_cancel _ _ _
  let Lr := l ×ˢ 𝓟 (Icc (0 : ℝ) 1)
  have hparam (d : ℂ) (h : ‖d‖ ≤ 1) :
      Tendsto (fun v : ℝ × ℝ => (v.1, (v.2 : ℂ) * d)) Lr L := by
    apply tendsto_fst.prodMk
    apply tendsto_principal.mpr
    apply eventually_prod_principal_iff.mpr
    exact Eventually.of_forall fun _ t ht =>
      mem_closedBall_zero_iff.mpr ((norm_line ht d).trans (h.trans (by norm_num)))
  have hcont (x d : ℂ) (hx : ‖x‖ ≤ 1) (h : ‖d‖ ≤ 1) :
      ∀ᶠ y in l, ContinuousOn (fun t : ℝ => B y ((t : ℂ) * d + x)) (Icc 0 1) := by
    filter_upwards [hgood] with y hy
    have hBcont : ContinuousOn (B y) (ball 0 5) :=
      fun u hu => (hy.2.2.2.1 u hu).continuousAt.continuousWithinAt
    refine hBcont.comp (by fun_prop) ?_
    intro t ht
    exact hshift (mem_closedBall_zero_iff.mpr ((norm_line ht d).trans (h.trans (by norm_num)))) hx
  have hiF : ∀ᶠ y in l, ContinuousOn (fun t : ℝ => B y ((t : ℂ) + A) - B y (t : ℂ)) (Icc 0 1) := by
    filter_upwards [hcont A 1 (hAbd.trans hτ.le) (by simp), hcont 0 1 (by simp) (by simp)] with y ha h0
    simpa only [Pi.sub_def, mul_one, add_zero] using ha.sub h0
  have hiG : ∀ᶠ y in l,
      ContinuousOn (fun t : ℝ => (B y ((t : ℂ) * A + 1) - B y ((t : ℂ) * A)) * A) (Icc 0 1) := by
    filter_upwards [hcont 1 A (by simp) (hAbd.trans hτ.le), hcont 0 A (by simp) (hAbd.trans hτ.le)]
      with y h1 h0
    simpa only [Pi.mul_def, Pi.sub_def, add_zero] using (h1.sub h0).mul (continuousOn_const (c := A))
  have htF := interval_limit hiF
    (by simpa only [Function.comp_def, mul_one] using hAlim.comp (hparam 1 (by simp)))
  have htG := interval_limit hiG
    (((hGlim.comp (hparam A (hAbd.trans hτ.le))).mul tendsto_const_nhds) :
      Tendsto (fun v : ℝ × ℝ => (B v.1 ((v.2 : ℂ) * A + 1) - B v.1 ((v.2 : ℂ) * A)) * A)
        Lr (𝓝 (log (1 + endGamma r C s) * A)))
  have hident := hgood.mono fun y hy =>
    parallelogram (B := B y) (fun u hu => (hy.2.2.2.1 _ hu).differentiableWithinAt)
      A (hAbd.trans hτ.le)
  simpa [mul_comm] using tendsto_nhds_unique_of_eventuallyEq htF htG hident

private theorem infinite_end_displacement {ι : Type*} {l : Filter ι}
    {r : ι → CylinderReturn} {θ : ι → ℝ} {mStar : ℝ → ℝ} {C : ι → CylinderData}
    (hout : CylinderOutput l r θ mStar C)
    (hm : InfiniteEndMultipliers l r C) :
    InfiniteEndDisplacement l r C := by
  rcases hout.1 with ⟨hb, hτ, -, -, -, -, hv, hd, -, -, -, -, -⟩
  have hends := hout.2.1.mono (fun _ h => h.2.2.1)
  have hτsmall := hτ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [hb, hv 1 zero_lt_one, hd 1 zero_lt_one, hends, hτsmall,
    hm.1 (1 / 40) (by norm_num), hm.2] with i hi hv hd he hτ hγ hm
  intro s hs
  obtain ⟨hτpos, hg, hw, -, hl, heq⟩ := hi
  obtain ⟨hbound, -, hsign, hlam, hne⟩ := hm s hs
  have hgsmall := hγ s hs
  have hLamsmall : ‖endLambda (r i) (C i) s - 1‖ < 1 := by
    have h := mul_le_of_le_one_right hτpos.le (show ‖endGamma (r i) (C i) s‖ ≤ 1 by linarith)
    linarith
  obtain ⟨A, hA⟩ := displacement_limit (C i) s hg.2.1 hs hl
  obtain ⟨hAbd, hlog⟩ :=
    end_log_identity (r i) (C i) s hg he hs hw hv hd hl heq hgsmall hLamsmall (by linarith) hA
  refine ⟨A, hA, hlog, ?_⟩
  have hmpos : 0 < returnNumerator (r i).h (r i).k := by
    by_contra! hh
    have heq := numerator_mul_gcd (r i).h (r i).k
    rw [Nat.eq_zero_of_le_zero hh, zero_mul] at heq
    exact (Nat.ne_of_gt (r i).times.1) heq.symm
  exact displacement_sign hmpos (returnNumerator_lt _ _ (r i).times)
    (hAbd.trans_lt (by linarith)) hsign hlam hne
    (end_multiplier_power (r i) (C i) s he hs) hlog

theorem fixed_infinite_end_displacement : fixed_infinite_end_displacement_type := by
  intro f u r θ mStar C hf hh hout
  exact infinite_end_displacement hout (fixed_infinite_end_multipliers f u r θ mStar C hf hh hout)

theorem successive_infinite_end_displacement : successive_infinite_end_displacement_type := by
  intro f outer inner r θ mStar C hf hh hout
  exact infinite_end_displacement hout
    (successive_infinite_end_multipliers f outer inner r θ mStar C hf hh hout)

end YeChenII
