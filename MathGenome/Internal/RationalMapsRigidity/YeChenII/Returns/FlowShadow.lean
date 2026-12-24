import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowShadow
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOnestep
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtSampling
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Area
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace YeChenIIFlowShadowProof

open YeChenII (flowDerivativeWeightComparison flowOneStep)

open YeChenII.RtFlowDataSpec YeChenII.RtFlowBoundsSpec YeChenII.RtOnestepSpec YeChenII.RtSamplingSpec
open YeChenII.FlowShadowSpec YeChenII.AreaSpec YeChenII.FlowStepSpec

open private orbit_with_margin timeOrbit_succ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtSampling

private theorem rectangle_open (M a b T : ℝ) : IsOpen (flowRectangle M a b T) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private theorem regular_rectangle {D : FlowDomain} {η M a b T δ : ℝ} {J : ℤ}
    {σ : ℂ} {p inverse Φ : ℂ → ℂ} {U : Set ℂ} {φ : ℝ → ℂ → ℂ}
    (_hM : 0 < M)
    (hinit : FlowInitialSquare D η M σ p U inverse)
    (hfirst : FlowFirstReturn D η M a b T δ (flowInitialChart σ inverse) φ)
    (hrect : FlowExtendedRectangle D η M a b T δ J (flowInitialChart σ inverse) Φ φ) :
    RegularTimeChart D η (flowRectangle M a b T) Φ := by
  let R := flowRectangle M a b T
  let Φ₀ := flowInitialChart σ inverse
  obtain ⟨⟨ha, hab, hb, _⟩, _, hreturn⟩ := hfirst
  obtain ⟨_, hmaps, hderiv, _, hmiddle, _, _, hleft, hright⟩ := hrect
  obtain ⟨_, _, _, _, _, _, _, hsquare, _, _, _, _, hinjProject, _⟩ := hinit
  have hsub : flowHalvedInterval a b ⊆ Ioo a b := by
    intro v hv
    change (3 * a + b) / 4 < v ∧ v < (a + 3 * b) / 4 at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hinj : InjOn Φ₀ U := fun _ hx _ hy he =>
    hinjProject hx hy (congrArg D.project he)
  intro w hw
  refine ⟨hmaps hw, ?_, hderiv w hw⟩
  have hlocal (V : Set ℂ) (hV : IsOpen V) (hwV : w ∈ V) (hVR : V ⊆ R)
      (hinjV : InjOn Φ V) : D.Δ (Φ w) ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV w hwV
    have hzero := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      (ball w r) Φ ⟨⟨w, mem_ball_self hr⟩, isOpen_ball, (convex_ball w r).isPreconnected⟩
      ⟨isOpen_ball, fun z hz => (hderiv z (hVR (hball hz))).differentiableAt⟩
      (hinjV.mono hball) w (mem_ball_self hr)
    intro hz
    apply hzero
    rw [(hderiv w hw).deriv, flowField, ite_eq_left hz]
  have hwre : -(M / 16) < w.re ∧ w.re < T + M / 16 := hw.1
  rcases le_or_gt w.re 0 with hw₀ | hw₀
  · let V := R ∩ {z : ℂ | |z.re| < M / 16}
    apply hlocal V ((rectangle_open M a b T).inter
      (isOpen_lt Complex.continuous_re.abs continuous_const))
      ⟨hw, abs_lt.mpr ⟨hwre.1, by linarith⟩⟩ inter_subset_left
    have hm (z : ℂ) (hz : z ∈ V) : z ∈ U := by
      have hv := hsub hz.1.2
      have hr : |z.re| < M / 16 := hz.2
      exact hsquare ⟨by linarith, abs_le.mpr
        ⟨by linarith [ha, hv.1], by linarith [hb, hv.2]⟩⟩
    intro x hx y hy hxy
    rw [hleft x hx.2 hx.1.2,
      hleft y hy.2 hy.1.2] at hxy
    exact hinj (hm x hx) (hm y hy) hxy
  · rcases lt_or_ge w.re T with hwT | hwT
    · let V := R ∩ Complex.re ⁻¹' Ioo 0 T
      exact hlocal V ((rectangle_open M a b T).inter
        (isOpen_Ioo.preimage Complex.continuous_re)) ⟨hw, hw₀, hwT⟩
        inter_subset_left (fun _ hx _ hy he =>
          hmiddle ⟨hx.1, hx.2.1.le, hx.2.2⟩
            ⟨hy.1, hy.2.1.le, hy.2.2⟩ (congrArg D.project he))
    · let V := R ∩ {z : ℂ | |z.re - T| < M / 16}
      let shift := fun z : ℂ => z - (T : ℂ) + (δ : ℂ) * Complex.I
      apply hlocal V ((rectangle_open M a b T).inter
        (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const))
        ⟨hw, (show |w.re - T| < M / 16 from abs_lt.mpr ⟨by linarith, by linarith [hwre.2]⟩)⟩ inter_subset_left
      have hm (z : ℂ) (hz : z ∈ V) : shift z ∈ U := by
        have hi := (hreturn z.im (hsub hz.1.2)).2.2.2.2.1
        simp only [flowTransversalHeights, mem_Icc] at hi
        have hr : |z.re - T| < M / 16 := hz.2
        apply hsquare
        change |(shift z).re| ≤ M ∧ |(shift z).im| ≤ M
        simp only [shift, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
          Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.add_im,
          Complex.sub_im, sub_zero, Complex.mul_I_im]
        exact ⟨by linarith, abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
      intro x hx y hy hxy
      rw [hright x hx.2 hx.1.2,
        hright y hy.2 hy.1.2] at hxy
      have h := hinj (hm x hx) (hm y hy) (add_right_cancel hxy)
      dsimp [shift] at h
      exact sub_left_inj.mp (add_right_cancel h)

private theorem square_open (M a b : ℝ) : IsOpen (flowSamplingSquare M a b) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)

private theorem floor_time_bounds {η T s : ℝ} (hη : 0 < η) (hTs : 0 ≤ T + s) :
    let m := ⌊(T + s) / η⌋₊
    (m : ℝ) * η ≤ T + s ∧ T + s < (m : ℝ) * η + η := by
  dsimp only
  refine ⟨(le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hTs hη.le)), ?_⟩
  simpa only [add_mul, one_mul] using (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one ((T + s) / η))

private theorem ideal_margin {η M a b T s : ℝ} {w : ℂ}
    (hM : 10000 < M) (hab : b - a = M / 10) (hs : |s| < 2)
    (htime : ((⌊(T + s) / η⌋₊ : ℕ) : ℝ) * η ≤ T + s)
    (hw : w ∈ flowSamplingSquare M a b) :
    timeSegmentMargin (flowRectangle M a b T) 2 η ⌊(T + s) / η⌋₊ w := by
  have hre := abs_lt.mp hw.1
  have him := abs_lt.mp hw.2
  intro t ht z hz
  have hn : ‖z - (w + (t : ℂ))‖ < 2 := by simpa [mem_ball, dist_eq_norm] using hz
  have hr := (Complex.abs_re_le_norm (z - (w + (t : ℂ)))).trans_lt hn
  have hi := (Complex.abs_im_le_norm (z - (w + (t : ℂ)))).trans_lt hn
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero] at hr hi
  change (-(M / 16) < z.re ∧ z.re < T + M / 16) ∧
    ((3 * a + b) / 4 < z.im ∧ z.im < (a + 3 * b) / 4)
  rcases abs_lt.mp hr with ⟨hrl, hru⟩
  rcases abs_lt.mp hi with ⟨hil, hiu⟩
  have htl : 0 ≤ t := ht.1
  have htu := ht.2.trans htime
  have hsu := (abs_lt.mp hs).2
  exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩,
    ⟨by linarith [him.1], by linarith [him.2]⟩⟩

private theorem final_edge {η M a b T s : ℝ} {m : ℕ} {w e : ℂ}
    (hM : 10000 < M) (hab : b - a = M / 10) (hη : η ≤ 1)
    (hs : |s| < 2) (hw : w ∈ flowSamplingSquare M a b)
    (hm₁ : (m : ℝ) * η ≤ T + s) (hm₂ : T + s < (m : ℝ) * η + η)
    (he : ‖e‖ < 1) :
    let z := w + (((m : ℝ) * η : ℝ) : ℂ) + e
    |z.re - T| < M / 16 ∧ z.im ∈ flowHalvedInterval a b := by
  have hre := abs_lt.mp hw.1
  have him := abs_lt.mp hw.2
  have hsr := abs_lt.mp hs
  have her := abs_lt.mp ((Complex.abs_re_le_norm e).trans_lt he)
  have hei := abs_lt.mp ((Complex.abs_im_le_norm e).trans_lt he)
  dsimp only
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  change |w.re + (m : ℝ) * η + e.re - T| < M / 16 ∧
    ((3 * a + b) / 4 < w.im + e.im ∧ w.im + e.im < (a + 3 * b) / 4)
  exact ⟨abs_lt.mpr ⟨by linarith [hre.1, hsr.1, her.1], by linarith [hre.2, hsr.2, her.2]⟩,
    ⟨by linarith [him.1, hei.1], by linarith [him.2, hei.2]⟩⟩


/-- The one-step estimates are local in the chart, with all thresholds independent
of the chart and its return time. -/
private theorem uniform_one_step {ι : Type*} {l : Filter ι} {D : ι → FlowDomain} {η : ι → ℝ}
    (hη : positiveFlowSteps l η) (hb : FlowBounds l D η)
    (han : ∀ᶠ i in l, AnalyticOnNhd ℂ (D i).Δ (D i).displacementDomain) :
    ∀ᶠ i in l, ∀ R Φ, RegularTimeChart (D i) (η i) R Φ →
      ∀ w, ball w 1 ⊆ R →
        (D i).lift (Φ w) = Φ (w + (η i : ℂ) + flowStepError (η i) (D i).Δ (Φ w)) := by
  let Charts := {x : ι × Set ℂ × (ℂ → ℂ) // RegularTimeChart
    (D x.1) (η x.1) x.2.1 x.2.2}
  let index : Charts → ι := fun x => x.val.1
  let L := comap index l
  have ht : Tendsto index L l := tendsto_comap
  have hη' : positiveFlowSteps L (η ∘ index) := ⟨ht.eventually hη.1, hη.2.comp ht⟩
  have hb' : FlowBounds L (D ∘ index) (η ∘ index) := by
    obtain ⟨hcap, hτ, K, hK, hbound⟩ := hb
    exact ⟨fun ε hε => ht.eventually (hcap ε hε), hτ.comp ht, K, hK, ht.eventually hbound⟩
  have hstep := flowOneStep L (D ∘ index) (η ∘ index)
    (fun x : Charts => x.val.2.1) (fun x : Charts => x.val.2.2)
    hη' hb' (ht.eventually han) (Eventually.of_forall Subtype.property) 1 zero_lt_one
  have hstep' := eventually_comap.mp hstep
  filter_upwards [hstep'] with i hi
  intro R Φ hΦ w hw
  let x : Charts := ⟨(i, R, Φ), hΦ⟩
  exact (hi x rfl w hw).2.2.2.2

private def samplingConstant (A : ℝ) : ℝ :=
  (1 + 4 * ((2 : ℝ) / 8)) * A / (Real.pi * ((2 : ℝ) / 8) ^ 2)

private theorem sample_shadow {D : FlowDomain} {η M a b T A : ℝ} {Φ : ℂ → ℂ}
    (hM : 10000 < M) (hab : b - a = M / 10) (hT : M / 2 ≤ T)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hτ : 0 ≤ D.τ) (hA : 0 ≤ A)
    (hsmall : samplingConstant A * η ^ 2 * D.τ < 1)
    (hf : YeChenII.DiskSpec.HolomorphicOn (flowRectangle M a b T) (flowStepError η D.Δ ∘ Φ))
    (hstep : ∀ z ∈ flowRectangle M a b T,
      η / 2 ≤ ((η : ℂ) + flowStepError η D.Δ (Φ z)).re)
    (hmass : (∫⁻ z in flowRectangle M a b T,
      ENNReal.ofReal ‖(flowStepError η D.Δ ∘ Φ) z‖ ∂YeChenII.DiskSpec.planeArea) ≤
        ENNReal.ofReal (A * η ^ 3 * D.τ))
    (hdom : MapsTo Φ (flowRectangle M a b T) (flowStepErrorDomain D))
    (hone : ∀ w, ball w 1 ⊆ flowRectangle M a b T →
      D.lift (Φ w) = Φ (w + (η : ℂ) + flowStepError η D.Δ (Φ w))) :
    FlowShadowAt D η M a b T (samplingConstant A) Φ := by
  let R := flowRectangle M a b T
  let B := flowSamplingSquare M a b
  let f := flowStepError η D.Δ ∘ Φ
  let q := YeChenII.RtSamplingSpec.timeOrbit η f
  let steps := fun s : ℝ => ⌊(T + s) / η⌋₊
  let shift := fun j : ℕ => (((j : ℝ) * η : ℝ) : ℂ)
  let e := fun s w => q (steps s) w - w - shift (steps s)
  refine ⟨e, ?_⟩
  intro s hs
  let m := steps s
  have hTs : 0 ≤ T + s := by linarith [(abs_lt.mp hs).1]
  obtain ⟨hm₁, hm₂⟩ := floor_time_bounds hη hTs
  have hmargin (w : ℂ) (hw : w ∈ B) : timeSegmentMargin R 2 η m w :=
    ideal_margin hM hab hs hm₁ hw
  have hsample (w : ℂ) (hw : w ∈ B) (j : ℕ) (hj : j ≤ m) :
      q j w ∈ R ∧ ‖q j w - w - shift j‖ ≤ samplingConstant A * η ^ 2 * D.τ := by
    have h := orbit_with_margin hη hη₁ (show (0 : ℝ) < 2 by norm_num) hτ hA hf hstep
      (show (∫⁻ z in R, ENNReal.ofReal ‖f z‖) ≤ ENNReal.ofReal (A * η ^ 3 * D.τ) from hmass)
      (hmargin w hw) (show samplingConstant A * η ^ 2 * D.τ < 2 / 2 by simpa using hsmall) j hj
    exact ⟨h.1, h.2.1⟩
  have hball (w : ℂ) (hw : w ∈ B) (j : ℕ) (hj : j ≤ m) : ball (q j w) 1 ⊆ R := by
    intro z hz
    have hcast : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
    apply hmargin w hw ((j : ℝ) * η) ⟨by positivity, mul_le_mul_of_nonneg_right hcast hη.le⟩
    have hdist : dist (q j w) (w + shift j) < 1 := by
      rw [dist_eq_norm, ← sub_sub]
      exact (hsample w hw j hj).2.trans_lt hsmall
    exact (dist_triangle z (q j w) (w + shift j)).trans_lt (by
      have hz' : dist z (q j w) < 1 := hz
      linarith)
  have hq (w : ℂ) (hw : w ∈ B) (j : ℕ) (hj : j ≤ m) : DifferentiableAt ℂ (q j) w := by
    induction j with
    | zero => exact differentiableAt_id
    | succ j ih =>
      have hle := Nat.le_of_succ_le hj
      rw [show q (j + 1) = fun z => q j z + (η : ℂ) + f (q j z) from
        funext (timeOrbit_succ η f j)]
      exact ((ih hle).add_const _).add ((hf.2 _ (hsample w hw j hle).1).comp w (ih hle))
  refine ⟨⟨square_open M a b, fun w hw =>
      (((hq w hw m le_rfl).sub differentiableAt_id).sub_const _)⟩, ?_⟩
  intro w hw
  have hiterate (j : ℕ) (hj : j ≤ m) : D.lift^[j] (Φ w) = Φ (q j w) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hle := Nat.le_of_succ_le hj
      rw [Function.iterate_succ_apply', ih hle, hone _ (hball w hw j hle)]
      exact congrArg Φ (timeOrbit_succ η f j w).symm
  have he : ‖e s w‖ ≤ samplingConstant A * η ^ 2 * D.τ := (hsample w hw m le_rfl).2
  refine ⟨he, fun j hj => ⟨(hsample w hw j hj).1, hdom (hsample w hw j hj).1, hiterate j hj⟩, ?_⟩
  obtain ⟨hleft, hheight⟩ := final_edge hM hab hη₁ hs hw hm₁ hm₂ (he.trans_lt hsmall)
  refine ⟨hleft, hheight, (hiterate m le_rfl).trans ?_⟩
  congr 1
  dsimp [e, m]
  abel


private theorem pullback_mass {D : FlowDomain} {η C K : ℝ} {R : Set ℂ} {Φ : ℂ → ℂ}
    (hdom : MapsTo Φ R (flowStepErrorDomain D))
    (ha : ReturnAreaEstimate D η C K R Φ) :
    YeChenII.DiskSpec.HolomorphicOn R (flowStepError η D.Δ ∘ Φ) ∧
    (∫⁻ z in R, ENNReal.ofReal ‖(flowStepError η D.Δ ∘ Φ) z‖ ∂YeChenII.DiskSpec.planeArea) ≤
      ENNReal.ofReal ((2 * C * K) * η ^ 3 * D.τ) := by
  obtain ⟨Λ, _, hΛ, hhol, hint, _, _, _, _, _, hmass⟩ := ha
  have heq : EqOn (Λ ∘ D.project ∘ Φ) (flowStepError η D.Δ ∘ Φ) R :=
    fun z hz => hΛ (Φ z) (hdom hz)
  refine ⟨⟨hhol.1, ?_⟩, ?_⟩
  · intro z hz
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ R := hhol.1.mem_nhds hz
    exact (hhol.2 z hz).congr_of_eventuallyEq (hnear.mono (fun _ hw => (heq hw).symm))
  · calc
    _ = ∫⁻ z in R, ENNReal.ofReal ‖(Λ ∘ D.project ∘ Φ) z‖ ∂YeChenII.DiskSpec.planeArea :=
      setLIntegral_congr_fun hhol.1.measurableSet (fun z hz => congrArg (fun u : ℂ => ENNReal.ofReal ‖u‖) (heq hz).symm)
    _ = ENNReal.ofReal (∫ z in R, ‖(Λ ∘ D.project ∘ Φ) z‖ ∂YeChenII.DiskSpec.planeArea) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (fun z => norm_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (hmass.trans_eq (by ring))

universe u

theorem _root_.YeChenII.flowShadow_conditional :
    YeChenII.AreaSpec.flowArea_type.{u} → YeChenII.FlowShadowSpec.flowShadow_type.{u} := by
  intro area ι l hl D η M σ p inverse U hM hη hb han hext hinit hp hcyl
  have hMp : 0 < M := by linarith
  obtain ⟨CA, hCA, KA, hKA, _, harea, hreturn⟩ :=
    area l D η M σ p inverse U hMp hη hb hext hinit hp hcyl
  obtain ⟨c, hc, hext⟩ := hext
  obtain ⟨K, hK, hbounds⟩ := hb.2.2
  let A := 2 * CA * KA
  let C := samplingConstant A
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by unfold C samplingConstant; positivity
  have hcτ : Tendsto (fun i => C * (D i).τ) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hb.2.1
  have hsmall : ∀ᶠ i in l, C * η i ^ 2 * (D i).τ < 1 := by
    have ht : Tendsto (fun i => C * η i ^ 2 * (D i).τ) l (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C)).mul (hη.2.pow 2)).mul hb.2.1
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  have hinc : ∀ᶠ i in l, c * (D i).τ * (K * (D i).τ) ^ 2 < 1 / 2 := by
    have hKt : Tendsto (fun i => K * (D i).τ) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul hb.2.1
    have hct : Tendsto (fun i => c * (D i).τ) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul hb.2.1
    have ht : Tendsto (fun i => c * (D i).τ * (K * (D i).τ) ^ 2) l (𝓝 0) := by
      simpa using hct.mul (hKt.pow 2)
    exact ht.eventually (gt_mem_nhds (by norm_num))
  have hη₁ : ∀ᶠ i in l, η i ≤ 1 := (hη.2.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hi => hi.le)
  have hmain : ∀ᶠ i in l, ∀ a b T δ J Φ φ,
      let Φ₀ := flowInitialChart (σ i) (inverse i)
      FlowFirstReturn (D i) (η i) M a b T δ Φ₀ φ →
      FlowExtendedRectangle (D i) (η i) M a b T δ J Φ₀ Φ φ →
      FlowShadowAt (D i) (η i) M a b T C Φ := by
    filter_upwards [hinit, hη.1, hη₁, hsmall, hinc, hbounds, hext, harea,
      uniform_one_step hη hb han] with i hiI hiη hiη₁ hiSm hiInc hiB hiExt hiArea hiStep
    intro a b T δ J Φ φ Φ₀ hfirst hrect
    let R := flowRectangle M a b T
    have hreg := regular_rectangle hMp hiI.1 hfirst hrect
    obtain ⟨hseg, err, _, herr, _, hpt⟩ := hiExt
    have hdom : MapsTo Φ R (flowStepErrorDomain (D i)) :=
      fun w hw => hseg ⟨(hreg w hw).1, (hreg w hw).2.1⟩
    obtain ⟨cap, hcap⟩ := hiB.1
    have hcap₀ := (hiB.2.2.1 cap hcap).1 0 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    have hKτ : 0 ≤ K * (D i).τ := (by positivity :
      0 ≤ ‖(D i).Δ ((D i).capLift cap 0)‖ + ‖deriv (D i).Δ ((D i).capLift cap 0)‖).trans
        (hiB.2.2.2.1 _ hcap₀).2.1
    have hτ : 0 ≤ (D i).τ := nonneg_of_mul_nonneg_right hKτ hK
    obtain ⟨hf, hm⟩ := pullback_mass hdom (hiArea a b T δ J _ Φ φ hrect)
    apply sample_shadow hM hfirst.1.2.2.2 hfirst.2.1 hiη hiη₁ hτ hA.le hiSm hf _ hm hdom
      (hiStep R Φ hreg)
    intro w hw
    let z := Φ w
    have hz := (hreg w hw).1
    have hΔ : ‖(D i).Δ z‖ ≤ K * (D i).τ :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hiB.2.2.2.1 z (hiB.2.1 hz)).2.1
    have hwgt := (flowDerivativeWeightComparison (D i) z z 0 (by simp)).2.1
    have hηcτ : 0 ≤ c * η i * (D i).τ := by positivity
    have hnorm : ‖flowStepError (η i) (D i).Δ z‖ ≤ η i / 2 := calc
      _ = ‖err ((D i).project z)‖ := congrArg norm (herr z (hdom hw)).symm
      _ ≤ _ := hpt z hz
      _ ≤ (c * η i * (D i).τ) * 1 * (K * (D i).τ) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwgt hηcτ) (pow_le_pow_left₀ (norm_nonneg _) hΔ 2)
          (sq_nonneg _) (by positivity)
      _ = η i * (c * (D i).τ * (K * (D i).τ) ^ 2) := by ring
      _ ≤ _ := by simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left hiInc.le hiη.le
    have hre := (neg_le_abs (flowStepError (η i) (D i).Δ z).re).trans
      ((Complex.abs_re_le_norm _).trans hnorm)
    change η i / 2 ≤ ((η i : ℂ) + flowStepError (η i) (D i).Δ z).re
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  refine ⟨C, hC, hcτ, hmain, ?_⟩
  obtain ⟨a, b, hab, F, T, δ, hδ, hf⟩ := hreturn
  refine ⟨a, b, hab, F, T, δ, hδ, (hf.and_eventually hmain).mono ?_⟩
  rintro i ⟨⟨hcomp, hlen, hfirst, J, Φ, hrect, _⟩, hshadow⟩
  exact ⟨hcomp, hlen, hfirst, J, Φ, hrect, hshadow a b (T i) (δ i) J Φ _ hfirst hrect⟩

end YeChenIIFlowShadowProof

universe v8_closure_ebc5acd8216304d0_u0
theorem _root_.«YeChenII».«flowShadow» : _root_.«YeChenII».«FlowShadowSpec».«flowShadow_type».{v8_closure_ebc5acd8216304d0_u0} :=
  @_root_.«YeChenII».«flowShadow_conditional».{v8_closure_ebc5acd8216304d0_u0} (@_root_.«YeChenII».«flowArea».{v8_closure_ebc5acd8216304d0_u0})
