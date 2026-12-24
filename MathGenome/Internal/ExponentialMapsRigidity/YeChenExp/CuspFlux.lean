import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CuspFlux
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cusp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Deriv

open Set Filter MeasureTheory Complex Laplacian InnerProductSpace
open scoped Topology Interval

namespace YeChenExp

open Specs.YeChenExp.CuspFlux
open private hyperbolicComponent_of_two_omissions from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ArrayMetric

noncomputable section

abbrev logRadiusPoint := Specs.YeChenExp.CuspFlux.logRadiusPoint
abbrev cuspCircularMean := Specs.YeChenExp.CuspFlux.cuspCircularMean

private def polarVector (t θ : ℝ) : ℂ := Complex.exp ((t : ℂ) + (θ : ℂ) * I)

private theorem logRadiusPoint_eq (b : ℂ) (t θ : ℝ) :
    logRadiusPoint b t θ = b + polarVector t θ := rfl

private theorem norm_polarVector (t θ : ℝ) : ‖polarVector t θ‖ = Real.exp t := by
  simp [polarVector, Complex.norm_exp, Complex.mul_re]

private theorem continuous_polarVector : Continuous (fun z : ℝ × ℝ => polarVector z.1 z.2) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul_const I))

private theorem continuous_logRadiusPoint (b : ℂ) :
    Continuous (fun z : ℝ × ℝ => logRadiusPoint b z.1 z.2) :=
  continuous_const.add continuous_polarVector

private theorem hasDerivAt_polarVector_radial (t θ : ℝ) :
    HasDerivAt (fun s : ℝ => polarVector s θ) (polarVector t θ) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  exact by simpa [polarVector, Function.comp_def] using
    (Complex.hasDerivAt_exp ((t : ℂ) + (θ : ℂ) * I)).hasFDerivAt.restrictScalars ℝ
      |>.comp_hasDerivAt t (h.add_const ((θ : ℂ) * I))

private theorem hasDerivAt_polarVector_angular (t θ : ℝ) :
    HasDerivAt (fun s : ℝ => polarVector t s) (polarVector t θ * I) θ := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
  simpa [polarVector, mul_comm, Function.comp_def] using
    (Complex.hasDerivAt_exp ((t : ℂ) + (θ : ℂ) * I)).hasFDerivAt.restrictScalars ℝ
      |>.comp_hasDerivAt θ ((h.mul_const I).const_add (t : ℂ))

private theorem hasDerivAt_apply_fderiv {u : ℂ → ℝ} {γ v : ℝ → ℂ} {x : ℝ}
    {d a : ℂ} (hu : ContDiffAt ℝ 2 u (γ x))
    (hγ : HasDerivAt γ d x) (hv : HasDerivAt v a x) :
    HasDerivAt (fun s => fderiv ℝ u (γ s) (v s))
      (fderiv ℝ (fderiv ℝ u) (γ x) d (v x) + fderiv ℝ u (γ x) a) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) (γ x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hD.hasFDerivAt.comp_hasDerivAt x hγ).clm_apply hv

private def circularLog (U : Set ℂ) : ℂ → ℝ :=
  fun z => Real.log (hyperbolicDensity U z)

private theorem circularLog_contDiffAt {U : Set ℂ} (hU : IsOpen U)
    (hyp : ∀ z ∈ U, IsHyperbolicComponent U z) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ 2 (circularLog U) z := by
  have h := (hyperbolicDensity_contDiffOn hU hyp z hz).contDiffAt (hU.mem_nhds hz)
  exact (h.of_le (by simp)).log (ne_of_gt (hyperbolicDensity_pos (hyp z hz)))

private theorem polar_hessian_trace (u : ℂ → ℝ) (z : ℂ) (t θ : ℝ) :
    let v := polarVector t θ
    fderiv ℝ (fderiv ℝ u) z v v + fderiv ℝ (fderiv ℝ u) z (v * I) (v * I) =
      Real.exp (2 * t) * laplacian u z := by
  dsimp only
  let a : Circle := ⟨Complex.exp ((θ : ℂ) * I), by
    simp [Submonoid.unitSphere, Complex.norm_exp_ofReal_mul_I]⟩
  let e := Complex.orthonormalBasisOneI.map (rotation a)
  have htrace := laplacian_eq_iteratedFDeriv_orthonormalBasis u e
  have h := congrFun htrace z
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply] at h
  have hzero : e 0 = (a : ℂ) := by
    simp [e, Complex.coe_orthonormalBasisOneI]
  have hone : e 1 = (a : ℂ) * I := by
    simp [e, Complex.coe_orthonormalBasisOneI]
  have hv : polarVector t θ = Real.exp t • (a : ℂ) := by
    simp [polarVector, Complex.exp_add, Complex.ofReal_exp, a, Complex.real_smul]
  have hvI : polarVector t θ * I = Real.exp t • ((a : ℂ) * I) := by
    rw [hv, smul_mul_assoc]
  simp only [hzero, hone, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [show 2 * t = t + t by ring, Real.exp_add, hvI, hv, h]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

private theorem hasDerivAt_integral_compact {F G : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} {t B : ℝ}
    (hW : IsOpen W) (hB : 0 ≤ B) (ht : ∀ θ ∈ Icc 0 B, (t, θ) ∈ W)
    (hF : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) W)
    (hG : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) W)
    (hD : ∀ s θ : ℝ, (s, θ) ∈ W → HasDerivAt (fun x => F x θ) (G s θ) s) :
    HasDerivAt (fun s => ∫ θ in (0 : ℝ)..B, F s θ) (∫ θ in (0 : ℝ)..B, G t θ) t := by
  have hnear : ∀ᶠ s in 𝓝 t, ∀ θ ∈ Icc 0 B, (s, θ) ∈ W :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun θ hθ => hW.mem_nhds (ht θ hθ))
  have hcont {f : ℝ → ℝ → ℝ}
      (hf : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) W) {s : ℝ}
      (hs : ∀ θ ∈ Icc 0 B, (s, θ) ∈ W) : ContinuousOn (f s) (Icc 0 B) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn hs
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) B)).bddAbove_image
    ((hcont hG ht).norm)
  have hbound : ∀ᶠ s in 𝓝 t, ∀ θ ∈ Icc 0 B, ‖G s θ‖ < C + 1 :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun θ hθ => by
      have hc := hC (mem_image_of_mem (fun θ => ‖G t θ‖) hθ)
      exact ((hG _ (ht θ hθ)).continuousAt (hW.mem_nhds (ht θ hθ))).norm.eventually_lt
        continuousAt_const (by linarith))
  let V := {s | (∀ θ ∈ Icc 0 B, (s, θ) ∈ W) ∧ ∀ θ ∈ Icc 0 B, ‖G s θ‖ < C + 1}
  have hV : V ∈ 𝓝 t := hnear.and hbound
  have hsub : Ι (0 : ℝ) B ⊆ Icc 0 B := by simpa [uIcc_of_le hB] using (uIoc_subset_uIcc (a := (0 : ℝ)) (b := B))
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C + 1) hV ?_ ?_ ?_ ?_ (intervalIntegrable_const) ?_).2
  · filter_upwards [hnear] with s hs
    exact (hcont hF hs).aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono_set _ hsub)
  · exact (hcont hF ht).intervalIntegrable_of_Icc hB
  · exact (hcont hG ht).aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono_set _ hsub)
  · exact ae_of_all _ fun θ hθ s hs => (hs.2 θ (hsub hθ)).le
  · exact ae_of_all _ fun θ hθ s hs => hD s θ (hs.1 θ (hsub hθ))

set_option maxHeartbeats 700000 in
private theorem cuspCircularMean_derivatives {U : Set ℂ} (hU : IsOpen U)
    (hyp : ∀ z ∈ U, IsHyperbolicComponent U z) {b : ℂ} {t : ℝ}
    (ht : ∀ θ ∈ Icc 0 (2 * Real.pi), logRadiusPoint b t θ ∈ U) :
    HasDerivAt (cuspCircularMean U b)
      ((∫ θ in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ (fun z => Real.log (hyperbolicDensity U z)) (logRadiusPoint b t θ)
          (logRadiusPoint b t θ - b)) / (2 * Real.pi)) t ∧
      ∃ a : ℝ, 0 < a ∧ HasDerivAt (deriv (cuspCircularMean U b)) a t ∧
        a = (∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.exp (2 * t) * hyperbolicDensity U (logRadiusPoint b t θ) ^ 2) /
          (2 * Real.pi) := by
  let B := 2 * Real.pi
  have hB : 0 < B := by dsimp [B]; positivity
  let u := circularLog U
  let z := logRadiusPoint b
  let W : Set (ℝ × ℝ) := (fun x : ℝ × ℝ => z x.1 x.2) ⁻¹' U
  have hz := continuous_logRadiusPoint b
  have hW : IsOpen W := hU.preimage hz
  let F := fun s θ => u (z s θ)
  let G := fun s θ => fderiv ℝ u (z s θ) (polarVector s θ)
  let H := fun s θ =>
    fderiv ℝ (fderiv ℝ u) (z s θ) (polarVector s θ) (polarVector s θ) + G s θ
  let A := fun θ => fderiv ℝ u (z t θ) (polarVector t θ * I)
  let J := fun θ => fderiv ℝ (fderiv ℝ u) (z t θ) (polarVector t θ * I)
    (polarVector t θ * I) - G t θ
  have hu {s θ : ℝ} (h : (s, θ) ∈ W) : ContDiffAt ℝ 2 u (z s θ) :=
    circularLog_contDiffAt hU hyp h
  have hU0 : ContinuousOn u U := fun x hx =>
    (circularLog_contDiffAt hU hyp hx).continuousAt.continuousWithinAt
  have hU1 : ContinuousOn (fderiv ℝ u) U := fun x hx =>
    ((circularLog_contDiffAt hU hyp hx).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hU2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) U := fun x hx =>
    (((circularLog_contDiffAt hU hyp hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun x : ℝ × ℝ => F x.1 x.2) W :=
    hU0.comp hz.continuousOn (fun _ h => h)
  have hG : ContinuousOn (fun x : ℝ × ℝ => G x.1 x.2) W :=
    (hU1.comp hz.continuousOn (fun _ h => h)).clm_apply continuous_polarVector.continuousOn
  have hH : ContinuousOn (fun x : ℝ × ℝ => H x.1 x.2) W :=
    (((hU2.comp hz.continuousOn (fun _ h => h)).clm_apply
      continuous_polarVector.continuousOn).clm_apply continuous_polarVector.continuousOn).add hG
  have hr (s θ : ℝ) : HasDerivAt (fun x => z x θ) (polarVector s θ) s :=
    (hasDerivAt_polarVector_radial s θ).const_add b
  have ha (s θ : ℝ) : HasDerivAt (z s) (polarVector s θ * I) θ :=
    (hasDerivAt_polarVector_angular s θ).const_add b
  have hFG (s θ : ℝ) (h : (s, θ) ∈ W) : HasDerivAt (fun x => F x θ) (G s θ) s := by
    change HasDerivAt (u ∘ fun x => z x θ) _ s
    exact ((hu h).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hr s θ)
  have hGH (s θ : ℝ) (h : (s, θ) ∈ W) : HasDerivAt (fun x => G x θ) (H s θ) s :=
    hasDerivAt_apply_fderiv (hu h) (hr s θ) (hasDerivAt_polarVector_radial s θ)
  have hAJ (θ : ℝ) (hθ : θ ∈ Icc 0 B) : HasDerivAt A (J θ) θ := by
    have hv : HasDerivAt (fun x => polarVector t x * I) (-polarVector t θ) θ := by
      convert (hasDerivAt_polarVector_angular t θ).mul_const I using 1
      rw [mul_assoc, I_mul_I, mul_neg, mul_one]
    simpa [A, J, G, sub_eq_add_neg] using hasDerivAt_apply_fderiv (hu (ht θ hθ)) (ha t θ) hv
  have hnear : ∀ᶠ s in 𝓝 t, ∀ θ ∈ Icc 0 B, (s, θ) ∈ W :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun θ hθ => hW.mem_nhds (ht θ hθ))
  have hMF (s : ℝ) (hs : ∀ θ ∈ Icc 0 B, (s, θ) ∈ W) :
      HasDerivAt (cuspCircularMean U b) ((∫ θ in (0 : ℝ)..B, G s θ) / B) s :=
    (hasDerivAt_integral_compact hW hB.le hs hF hG hFG).div_const B
  have hMD := (hasDerivAt_integral_compact hW hB.le ht hG hH hGH).div_const B
  have heq : deriv (cuspCircularMean U b) =ᶠ[𝓝 t] fun s =>
      (∫ θ in (0 : ℝ)..B, G s θ) / B :=
    hnear.mono fun s hs => (hMF s hs).deriv
  have hMD' := hMD.congr_of_eventuallyEq heq
  have hJcont : ContinuousOn J (Icc 0 B) := by
    have hz' : ContinuousOn (z t) (Icc 0 B) :=
      (hz.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hv : Continuous (fun θ : ℝ => polarVector t θ * I) :=
      (continuous_polarVector.comp
        ((continuous_const (y := t)).prodMk continuous_id)).mul_const I
    exact (((hU2.comp hz' ht).clm_apply hv.continuousOn).clm_apply hv.continuousOn).sub
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn ht)
  have hJint : IntervalIntegrable J volume 0 B := hJcont.intervalIntegrable_of_Icc hB.le
  -- The angular first derivative has the same value at both ends of a period.
  have hJzero : (∫ θ in (0 : ℝ)..B, J θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB.le
      (fun θ hθ => (hAJ θ hθ).continuousAt.continuousWithinAt)
      (fun θ hθ => hAJ θ (Ioo_subset_Icc_self hθ)) hJint]
    have hper : polarVector t B = polarVector t 0 := by
      simp [polarVector, B, Complex.exp_add, Complex.exp_two_pi_mul_I]
    simp [A, z, logRadiusPoint_eq, hper]
  let K := fun θ => Real.exp (2 * t) * hyperbolicDensity U (z t θ) ^ 2
  have hKθ (θ : ℝ) (hθ : θ ∈ Icc 0 B) : H t θ + J θ = K θ := by
    have hh := polar_hessian_trace u (z t θ) t θ
    have hΔ := laplacian_log_hyperbolicDensity hU hyp (z t θ) (ht θ hθ)
    change laplacian u (z t θ) = _ at hΔ
    rw [hΔ] at hh
    dsimp only [H, J, K]
    linarith only [hh]
  let slice : ℝ → ℝ × ℝ := fun θ => (t, θ)
  have hslice : Continuous slice := (continuous_const (y := t)).prodMk continuous_id
  have hsliceW : MapsTo slice (Icc 0 B) W := ht
  have hHcont : ContinuousOn (H t) (Icc 0 B) := by
    change ContinuousOn ((fun x : ℝ × ℝ => H x.1 x.2) ∘ slice) (Icc 0 B)
    exact hH.comp hslice.continuousOn hsliceW
  have hKcont : ContinuousOn K (Icc 0 B) := (hHcont.add hJcont).congr
    (fun θ hθ => (hKθ θ hθ).symm)
  have hInt : (∫ θ in (0 : ℝ)..B, H t θ) = ∫ θ in (0 : ℝ)..B, K θ := by
    calc
      _ = (∫ θ in (0 : ℝ)..B, H t θ) + (∫ θ in (0 : ℝ)..B, J θ) := by rw [hJzero, add_zero]
      _ = ∫ θ in (0 : ℝ)..B, (H t θ + J θ) :=
        (intervalIntegral.integral_add (hHcont.intervalIntegrable_of_Icc hB.le) hJint).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hB.le]
        exact fun θ hθ => hKθ θ hθ
  have hFirst : (∫ θ in (0 : ℝ)..B,
      fderiv ℝ (fun z => Real.log (hyperbolicDensity U z)) (z t θ) (z t θ - b)) =
      ∫ θ in (0 : ℝ)..B, G t θ := by
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [G, u, z, logRadiusPoint_eq, add_sub_cancel_left]
    rfl
  refine ⟨?_, (∫ θ in (0 : ℝ)..B, H t θ) / B, div_pos ?_ hB, hMD', ?_⟩
  · change HasDerivAt (cuspCircularMean U b) (_ / B) t
    rw [hFirst]
    exact hMF t ht
  · rw [hInt]
    exact intervalIntegral.integral_pos hB hKcont
      (fun θ hθ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨0, ⟨le_rfl, hB.le⟩, mul_pos (Real.exp_pos _) (sq_pos_of_pos
        (hyperbolicDensity_pos (hyp _ (ht 0 ⟨le_rfl, hB.le⟩))))⟩
  · rw [hInt]

/-- In logarithmic radius, the derivative of the mean is the average of the
radial differential applied to the radius vector. -/
theorem cuspCircularMean_hasDerivAt {U : Set ℂ} (hU : IsOpen U)
    (hyp : ∀ z ∈ U, IsHyperbolicComponent U z) {b : ℂ} {t : ℝ}
    (ht : ∀ θ ∈ Icc 0 (2 * Real.pi), logRadiusPoint b t θ ∈ U) :
    HasDerivAt (cuspCircularMean U b)
      ((∫ θ in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ (fun z => Real.log (hyperbolicDensity U z)) (logRadiusPoint b t θ)
          (logRadiusPoint b t θ - b)) / (2 * Real.pi)) t :=
  (cuspCircularMean_derivatives hU hyp ht).1

private theorem hyperbolicComponent_compl_finite {Z : Set ℂ} (hZ : Z.Finite)
    (hTwo : ∃ p ∈ Z, ∃ q ∈ Z, p ≠ q) (z : ℂ) (hz : z ∈ Zᶜ) :
    IsHyperbolicComponent Zᶜ z := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hTwo
  exact hyperbolicComponent_of_two_omissions hZ.isClosed.isOpen_compl hpq (by simpa)
    (by simpa) hz

theorem cuspCircularMean_secondDerivative : cuspCircularMean_secondDerivative_type := by
  intro Z hZ hTwo b t ht
  exact (cuspCircularMean_derivatives hZ.isClosed.isOpen_compl
    (hyperbolicComponent_compl_finite hZ hTwo) ht).2

private theorem derivative_limit_atTop {f : ℝ → ℝ} {k C : ℝ}
    (hSmooth : ∀ᶠ t in atTop, DifferentiableAt ℝ f t ∧
      ∃ a ≥ 0, HasDerivAt (deriv f) a t)
    (hEstimate : ∀ᶠ t in atTop, |f t - k * t + Real.log t| ≤ C) :
    Tendsto (deriv f) atTop (𝓝 k) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hSmooth.and hEstimate)
  have hdiff {t : ℝ} (ht : t ∈ Ioi T) := (hT t ht.le).1.1
  have hc : ConvexOn ℝ (Ioi T) f := by
    apply convexOn_of_deriv2_nonneg (convex_Ioi T)
    · exact fun t ht => (hdiff ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hdiff ht).differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      obtain ⟨a, _, hd⟩ := (hT t ht.le).1.2
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      obtain ⟨a, ha, hd⟩ := (hT t ht.le).1.2
      change 0 ≤ deriv (deriv f) t
      simpa only [hd.deriv] using ha
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  let D := 2 * C + |Real.log 2|
  refine ⟨max (2 * (max T 0 + 1)) ((2 * D + 1) / ε), fun t ht => ?_⟩
  have ht' := (le_max_left _ _).trans ht
  have hhalf : T < t / 2 := by linarith [le_max_left T 0]
  have hpos : 0 < t / 2 := by linarith [le_max_right T 0]
  have htT : t ∈ Ioi T := by
    change T < t
    linarith
  have htwo : 2 * t ∈ Ioi T := by
    change T < 2 * t
    linarith
  -- The left and right secants bound the derivative at t.
  have hl := hc.slope_le_deriv hhalf htT (by linarith) (hdiff htT)
  have hr := hc.deriv_le_slope htT htwo (by linarith) (hdiff htT)
  have htl : |f (t / 2) - k * (t / 2) + Real.log (t / 2)| ≤ C := (hT _ hhalf.le).2
  have htm := (hT _ (le_of_lt htT)).2
  have htr := (hT _ (le_of_lt htwo)).2
  rw [Real.log_div (by linarith : t ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at htl
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : t ≠ 0)] at htr
  have hδ : 2 * D < ε * t := by
    have H := (div_le_iff₀ hε).1 ((le_max_right _ _).trans ht)
    linarith
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith [abs_nonneg (f t - k * t + Real.log t), abs_nonneg (Real.log 2)]
  rw [slope_def_field] at hl hr
  have hl' := (div_le_iff₀ (show 0 < t - t / 2 by linarith)).1 hl
  have hr' := (le_div_iff₀ (show 0 < 2 * t - t by linarith)).1 hr
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have hb : -(t / 2) * ε < f t - f (t / 2) - k * (t / 2) := by
      dsimp [D] at hδ
      linarith [(abs_le.1 htm).1, (abs_le.1 htl).2, le_abs_self (Real.log 2)]
    apply lt_of_mul_lt_mul_right ?_ hpos.le
    nlinarith only [hl', hb]
  · have hb : f (2 * t) - f t - k * t < ε * t := by
      dsimp [D] at hD hδ
      linarith [(abs_le.1 htr).2, (abs_le.1 htm).1, neg_abs_le (Real.log 2)]
    apply lt_of_mul_lt_mul_right ?_ (show 0 ≤ t by linarith)
    nlinarith only [hr', hb]

private theorem derivative_limit_atBot {f : ℝ → ℝ} {C : ℝ}
    (hSmooth : ∀ᶠ t in atBot, DifferentiableAt ℝ f t ∧
      ∃ a ≥ 0, HasDerivAt (deriv f) a t)
    (hEstimate : ∀ᶠ t in atBot, abs (f t + t + Real.log |t|) ≤ C) :
    Tendsto (deriv f) atBot (𝓝 (-1)) := by
  let g : ℝ → ℝ := fun t => f (-t)
  have hEq : deriv g =ᶠ[atTop] fun t => -deriv f (-t) := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually hSmooth] with t ht
    simpa [g, Function.comp_def] using (ht.1.hasDerivAt.comp t (hasDerivAt_neg t)).deriv
  have hs : ∀ᶠ t in atTop, DifferentiableAt ℝ g t ∧
      ∃ a ≥ 0, HasDerivAt (deriv g) a t := by
    obtain ⟨T, hT⟩ := eventually_atBot.1 hSmooth
    filter_upwards [eventually_gt_atTop (-T)] with t ht
    have ht' : -t < T := by linarith
    have ⟨hf, a, ha, hd⟩ := hT (-t) ht'.le
    refine ⟨(hf.hasDerivAt.comp t (hasDerivAt_neg t)).differentiableAt, a, ha, ?_⟩
    have he : deriv g =ᶠ[𝓝 t] fun x => -deriv f (-x) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      have hx' : -x ≤ T := by linarith [show -T < x from hx]
      simpa [g, Function.comp_def] using
        ((hT (-x) hx').1.hasDerivAt.comp x (hasDerivAt_neg x)).deriv
    have hg : HasDerivAt (fun x => -deriv f (-x)) a t := by
      change HasDerivAt (-(deriv f ∘ fun x => -x)) a t
      simpa only [mul_neg, mul_one, neg_neg] using (hd.comp t (hasDerivAt_neg t)).neg
    exact hg.congr_of_eventuallyEq he
  have hm : ∀ᶠ t in atTop, |g t - (1 : ℝ) * t + Real.log t| ≤ C := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually hEstimate, eventually_gt_atTop (0 : ℝ)]
      with t ht hp
    simpa [g, abs_of_pos hp, sub_eq_add_neg] using ht
  have hd := (derivative_limit_atTop hs hm).congr' hEq
  simpa [Function.comp_def] using hd.neg.comp
    (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop)

private theorem mean_estimate {U : Set ℂ} (hU : IsOpen U)
    (hyp : ∀ z ∈ U, IsHyperbolicComponent U z) {b : ℂ} {t c C : ℝ}
    (ht : t ≠ 0) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ θ ∈ Icc 0 (2 * Real.pi),
      let z := logRadiusPoint b t θ
      z ∈ U ∧ c / (Real.exp t * |t|) ≤ hyperbolicDensity U z ∧
        hyperbolicDensity U z ≤ C / (Real.exp t * |t|)) :
    abs (cuspCircularMean U b t + t + Real.log |t|) ≤ max |Real.log c| |Real.log C| := by
  let B := 2 * Real.pi
  let u := fun θ => circularLog U (logRadiusPoint b t θ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hden : 0 < Real.exp t * |t| := mul_pos (Real.exp_pos t) (abs_pos.2 ht)
  have hdenlog : Real.log (Real.exp t * |t|) = t + Real.log |t| := by
    rw [Real.log_mul (Real.exp_ne_zero t) (abs_ne_zero.2 ht), Real.log_exp]
  have hint : IntervalIntegrable u volume 0 B := by
    apply ContinuousOn.intervalIntegrable_of_Icc hB.le
    have hz : Continuous (logRadiusPoint b t) :=
      (continuous_logRadiusPoint b).comp ((continuous_const (y := t)).prodMk continuous_id)
    intro θ hθ
    exact ((circularLog_contDiffAt hU hyp (h θ hθ).1).continuousAt.comp hz.continuousAt
      ).continuousWithinAt
  have hl (θ : ℝ) (hθ : θ ∈ Icc 0 B) : Real.log c - (t + Real.log |t|) ≤ u θ := by
    rw [← hdenlog, ← Real.log_div hc.ne' hden.ne']
    exact Real.log_le_log (div_pos hc hden) (h θ hθ).2.1
  have hr (θ : ℝ) (hθ : θ ∈ Icc 0 B) : u θ ≤ Real.log C - (t + Real.log |t|) := by
    rw [← hdenlog, ← Real.log_div hC.ne' hden.ne']
    exact Real.log_le_log (hyperbolicDensity_pos (hyp _ (h θ hθ).1)) (h θ hθ).2.2
  have hiL := intervalIntegral.integral_mono_on hB.le intervalIntegrable_const hint hl
  have hiR := intervalIntegral.integral_mono_on hB.le hint intervalIntegrable_const hr
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hiL hiR
  have hL : Real.log c - (t + Real.log |t|) ≤ cuspCircularMean U b t :=
    (le_div_iff₀ hB).2 ((mul_comm _ _).trans_le hiL)
  have hR : cuspCircularMean U b t ≤ Real.log C - (t + Real.log |t|) :=
    (div_le_iff₀ hB).2 (hiR.trans_eq (mul_comm _ _))
  apply abs_le.2
  constructor
  · linarith only [hL, le_max_left (|Real.log c|) (|Real.log C|), neg_abs_le (Real.log c)]
  · linarith only [hR, le_max_right (|Real.log c|) (|Real.log C|), le_abs_self (Real.log C)]

theorem cuspCircularMean_finite_end : cuspCircularMean_finite_end_type := by
  intro Z hZ hTwo p hp
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ Z, p ≠ q := by
    obtain ⟨a, ha, b, hb, hab⟩ := hTwo
    by_cases he : p = a
    · exact ⟨b, hb, he.trans_ne hab⟩
    · exact ⟨a, ha, he⟩
  let U := Zᶜ
  have hU : IsOpen U := hZ.isClosed.isOpen_compl
  have hyp := hyperbolicComponent_compl_finite hZ hTwo
  have hpunctured : ∃ R : ℝ, 0 < R ∧ {z : ℂ | 0 < ‖z - p‖ ∧ ‖z - p‖ < R} ⊆ U := by
    have hOpen := ((hZ.subset (sdiff_subset : Z \ {p} ⊆ Z)).isClosed.isOpen_compl)
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hOpen p (by simp)
    refine ⟨R, hR, ?_⟩
    intro z hz
    have hz' : z ∈ Metric.ball p R := by simpa [Metric.mem_ball, dist_eq_norm] using hz.2
    have hn : z ≠ p := by
      intro he
      simpa [he] using hz.1
    exact fun hzZ => hsub hz' ⟨hzZ, by simpa using hn⟩
  obtain ⟨r, c, C, hr, _hr1, hc, hC, hcomp⟩ := hyperbolicDensity_finite_cusp
    hU hpq (by simpa [U]) (by simpa [U]) hpunctured
  have he : ∀ᶠ t in atBot, t < 0 ∧ ∀ θ ∈ Icc 0 (2 * Real.pi),
      let z := logRadiusPoint p t θ
      z ∈ U ∧ c / (Real.exp t * |t|) ≤ hyperbolicDensity U z ∧
        hyperbolicDensity U z ≤ C / (Real.exp t * |t|) := by
    filter_upwards [eventually_lt_atBot (min (Real.log r) 0)] with t ht
    have ht0 : t < 0 := lt_of_lt_of_le ht (min_le_right _ _)
    have htr : Real.exp t < r := (Real.lt_log_iff_exp_lt hr).1 (lt_of_lt_of_le ht (min_le_left _ _))
    refine ⟨ht0, fun θ _ => ?_⟩
    have hn : ‖logRadiusPoint p t θ - p‖ = Real.exp t := by
      rw [logRadiusPoint_eq, add_sub_cancel_left, norm_polarVector]
    simpa only [hn, one_div, Real.log_inv, Real.log_exp, abs_of_neg ht0] using
      hcomp (logRadiusPoint p t θ) (hn ▸ Real.exp_pos t) (hn ▸ htr)
  have hb : ∀ᶠ t in atBot,
      abs (cuspCircularMean U p t + t + Real.log |t|) ≤ max |Real.log c| |Real.log C| :=
    he.mono fun t ht => mean_estimate hU hyp ht.1.ne hc hC ht.2
  refine ⟨⟨_, hb⟩, derivative_limit_atBot ?_ hb⟩
  filter_upwards [he] with t ht
  obtain ⟨hd, a, ha, hda, _⟩ := cuspCircularMean_derivatives hU hyp (fun θ hθ => (ht.2 θ hθ).1)
  exact ⟨hd.differentiableAt, a, ha.le, hda⟩

theorem cuspCircularMean_infinite_end : cuspCircularMean_infinite_end_type := by
  intro Z hZ hTwo
  let U := Zᶜ
  have hU : IsOpen U := hZ.isClosed.isOpen_compl
  have hyp := hyperbolicComponent_compl_finite hZ hTwo
  obtain ⟨R, c, C, hR, hc, hC, hcomp⟩ := hyperbolicDensity_infinite_cusp hZ hTwo
  have he : ∀ᶠ t in atTop, 0 < t ∧ ∀ θ ∈ Icc 0 (2 * Real.pi),
      let z := logRadiusPoint 0 t θ
      z ∈ U ∧ c / (Real.exp t * |t|) ≤ hyperbolicDensity U z ∧
        hyperbolicDensity U z ≤ C / (Real.exp t * |t|) := by
    have hR0 : 0 < R := by linarith
    filter_upwards [eventually_gt_atTop (Real.log R)] with t ht
    have ht0 : 0 < t := (Real.log_pos hR).trans ht
    have htR : R < Real.exp t := (Real.log_lt_iff_lt_exp hR0).1 ht
    refine ⟨ht0, fun θ _ => ?_⟩
    have hn : ‖logRadiusPoint 0 t θ‖ = Real.exp t := by
      rw [logRadiusPoint_eq, zero_add, norm_polarVector]
    simpa only [hn, Real.log_exp, abs_of_pos ht0] using
      hcomp (logRadiusPoint 0 t θ) (hn ▸ htR)
  have hb : ∀ᶠ t in atTop,
      abs (cuspCircularMean U 0 t + t + Real.log |t|) ≤ max |Real.log c| |Real.log C| :=
    he.mono fun t ht => mean_estimate hU hyp ht.1.ne' hc hC ht.2
  refine ⟨⟨_, hb⟩, derivative_limit_atTop (C := max |Real.log c| |Real.log C|) ?_ ?_⟩
  · filter_upwards [he] with t ht
    obtain ⟨hd, a, ha, hda, _⟩ := cuspCircularMean_derivatives hU hyp (fun θ hθ => (ht.2 θ hθ).1)
    exact ⟨hd.differentiableAt, a, ha.le, hda⟩
  · filter_upwards [he, hb] with t ht hb'
    simpa [abs_of_pos ht.1, sub_eq_add_neg] using hb'

end

end YeChenExp
