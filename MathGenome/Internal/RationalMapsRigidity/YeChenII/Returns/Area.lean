import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Area
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRectangle

noncomputable section

open Filter Set MeasureTheory Function
open scoped ENNReal Topology

namespace YeChenII

open RtFlowDataSpec RtFlowBoundsSpec FlowStepSpec FormSpec FlowPeriodsSpec AreaSpec
open DiskSpec (planeArea)
local notation "FlowDomain" => RtFlowDataSpec.FlowDomain

private theorem area_weight_continuous (D : FlowDomain) :
    Continuous D.derivativeWeight := by
  cases D with
  | disk => exact continuous_const
  | cylinder B =>
    change Continuous (fun z : ℂ => ((1 + Metric.infDist z.im
      (FlowDomain.cylinder B).capHeights) ^ 2)⁻¹)
    have hc := (Metric.continuous_infDist_pt (s := (FlowDomain.cylinder B).capHeights)).comp
      Complex.continuous_im
    exact ((continuous_const.add hc).pow 2).inv₀ fun z => by
      have := Metric.infDist_nonneg (x := z.im) (s := (FlowDomain.cylinder B).capHeights)
      exact pow_ne_zero _ (by linarith : 1 + Metric.infDist z.im (FlowDomain.cylinder B).capHeights ≠ 0)

private theorem area_weight_nonneg (D : FlowDomain) (z : ℂ) :
    0 ≤ D.derivativeWeight z := by
  cases D with
  | disk => exact zero_le_one
  | cylinder => exact inv_nonneg.mpr (sq_nonneg _)

private theorem area_project_differentiable (D : FlowDomain) :
    Differentiable ℂ D.project := by
  cases D with
  | disk => exact differentiable_id
  | cylinder B =>
    exact Complex.differentiable_exp.comp (differentiable_id.const_mul _)

private theorem area_project_sub_int (B : RtCylDataSpec.CylinderData) (z : ℂ) (k : ℤ) :
    (FlowDomain.cylinder B).project (z - (k : ℂ)) = (FlowDomain.cylinder B).project z := by
  let D := FlowDomain.cylinder B
  have hsign : D.coordinateSign = -1 ∨ D.coordinateSign = 1 := by
    change (if B.heights.lower = ⊥ then (-1 : ℝ) else 1) = -1 ∨
      (if B.heights.lower = ⊥ then (-1 : ℝ) else 1) = 1
    split <;> simp
  change Complex.exp (D.exponentialFactor * (z - (k : ℂ))) =
    Complex.exp (D.exponentialFactor * z)
  have hperiod (n : ℤ) :
      Complex.exp (D.exponentialFactor * z + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
        Complex.exp (D.exponentialFactor * z) := by
    exact (Complex.exp_periodic.int_mul n) _
  rcases hsign with hs | hs
  · convert hperiod k using 2
    unfold RtFlowDataSpec.FlowDomain.exponentialFactor
    rw [hs]
    push_cast
    ring
  · convert hperiod (-k) using 2
    unfold RtFlowDataSpec.FlowDomain.exponentialFactor
    rw [hs]
    push_cast
    ring

/-- The conformal change of variables on a single measurable injectivity piece. -/
private theorem area_injective_piece {s : Set ℂ} {f : ℂ → ℂ} (hs : MeasurableSet s)
    (hi : InjOn f s) (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) (g : ℂ → ℝ) :
    MeasurableSet (f '' s) ∧
      (∫⁻ y in f '' s, ENNReal.ofReal (g y) ∂planeArea) =
      ∫⁻ z in s, ENNReal.ofReal (g (f z) * ‖deriv f z‖ ^ 2) ∂planeArea := by
  obtain ⟨hm, hchange, _⟩ := Change.plane_change f s (fderiv ℝ f) hs hi
    (fun z hz => (hf z hz).restrictScalars ℝ |>.hasFDerivAt.hasFDerivWithinAt)
  refine ⟨hm, (hchange (fun y => ENNReal.ofReal (g y))).trans ?_⟩
  apply setLIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [Change.abs_det_complex f z (hf z hz), mul_comm (g (f z)),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖deriv f z‖ ^ 2)]

/-- On a piece injective after projection, the area is bounded by that of the
fundamental representatives. The half-open strips include their left edges. -/
private theorem area_projected_piece (D : FlowDomain) {s : Set ℂ} {Φ : ℂ → ℂ}
    (hs : MeasurableSet s) (hΦ : ∀ z ∈ s, DifferentiableAt ℂ Φ z)
    (hmap : MapsTo Φ s D.omegaLift) (hinj : InjOn (D.project ∘ Φ) s) :
    (∫⁻ w in s, ENNReal.ofReal (D.derivativeWeight (Φ w) * ‖deriv Φ w‖ ^ 2) ∂planeArea) ≤
      ∫⁻ z in D.flatRepresentatives, ENNReal.ofReal (D.derivativeWeight z) ∂planeArea := by
  cases D with
  | disk W Δ =>
    have hi : InjOn Φ s := fun x hx y hy h => hinj hx hy h
    rw [← (area_injective_piece hs hi hΦ (FlowDomain.disk W Δ).derivativeWeight).2]
    exact lintegral_mono_set (image_subset_iff.mpr hmap)
  | cylinder B =>
    classical
    let D := FlowDomain.cylinder B
    let part : ℤ → Set ℂ := fun n => {w ∈ s | ⌊(Φ w).re⌋ = n}
    let shift : ℤ → ℂ → ℂ := fun n w => Φ w - (n : ℂ)
    let imagePart : ℤ → Set ℂ := fun n => shift n '' part n
    have hΦcont : ContinuousOn Φ s := fun w hw => (hΦ w hw).continuousAt.continuousWithinAt
    have hΦmeas : Measurable (s.piecewise Φ (fun _ => (0 : ℂ))) :=
      hΦcont.measurable_piecewise continuous_const.continuousOn hs
    have hpart (n : ℤ) : MeasurableSet (part n) := by
      have hm := hs.inter ((measurableSet_Ico (a := (n : ℝ)) (b := (n : ℝ) + 1)).preimage
        (Complex.continuous_re.measurable.comp hΦmeas))
      convert hm using 1
      ext w
      by_cases hw : w ∈ s <;> simp [part, Set.piecewise, hw, Int.floor_eq_iff]
    have hunion : (⋃ n, part n) = s := by
      ext w
      simp [part]
    have hdisj : Pairwise (Disjoint on part) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun w hi hj => hij (hi.2.symm.trans hj.2)
    have hshift (n : ℤ) {w : ℂ} (hw : w ∈ s) :
        HasDerivAt (shift n) (deriv Φ w) w := (hΦ w hw).hasDerivAt.sub_const _
    have hproj (n : ℤ) (w : ℂ) : D.project (shift n w) = D.project (Φ w) :=
      area_project_sub_int B (Φ w) n
    have hshiftInj (n : ℤ) : InjOn (shift n) (part n) := by
      intro x hx y hy h
      apply hinj hx.1 hy.1
      change D.project (Φ x) = D.project (Φ y)
      rw [← hproj n x, ← hproj n y, h]
    have himage (n : ℤ) : MeasurableSet (imagePart n) ∧
        (∫⁻ y in imagePart n, ENNReal.ofReal (D.derivativeWeight y) ∂planeArea) =
        ∫⁻ w in part n, ENNReal.ofReal (D.derivativeWeight (Φ w) * ‖deriv Φ w‖ ^ 2) ∂planeArea := by
      obtain ⟨hm, he⟩ := area_injective_piece (hpart n) (hshiftInj n)
        (fun w hw => (hshift n hw.1).differentiableAt) D.derivativeWeight
      refine ⟨hm, he.trans (setLIntegral_congr_fun (hpart n) fun w hw => ?_)⟩
      have hh : (shift n w).im = (Φ w).im := by simp [shift, Complex.sub_im]
      have hd : D.derivativeWeight (shift n w) = D.derivativeWeight (Φ w) := by
        simp only [D, RtFlowDataSpec.FlowDomain.derivativeWeight, hh]
      rw [hd, (hshift n hw.1).deriv]
    have hdisjImage : Pairwise (Disjoint on imagePart) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      have hxy : x = y := by
        apply hinj hx.1 hy.1
        change D.project (Φ x) = D.project (Φ y)
        rw [← hproj i x, ← hproj j y, he]
      exact (Set.disjoint_left.mp (hdisj hij)) hx (hxy ▸ hy)
    have hsub : (⋃ n, imagePart n) ⊆ D.flatRepresentatives := by
      intro z hz
      obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.mp hz
      have hf : (n : ℝ) ≤ (Φ w).re ∧ (Φ w).re < (n : ℝ) + 1 :=
        Int.floor_eq_iff.mp hw.2
      have him : (shift n w).im = (Φ w).im := by simp [shift, Complex.sub_im]
      have hre : (shift n w).re = (Φ w).re - (n : ℝ) := by
        simp [shift, Complex.sub_re]
      refine ⟨?_, ?_⟩
      · have hm := hmap hw.1
        simpa only [D, RtFlowDataSpec.FlowDomain.omegaLift, RtCylDataSpec.CylinderInterval.strip,
          mem_ofPred_eq, him] using hm
      · exact ⟨by linarith [hf.1], by linarith [hf.2]⟩
    calc
      _ = ∑' n, ∫⁻ w in part n,
          ENNReal.ofReal (D.derivativeWeight (Φ w) * ‖deriv Φ w‖ ^ 2) ∂planeArea := by
        conv_lhs => rw [← hunion]
        exact lintegral_iUnion hpart hdisj _
      _ = ∫⁻ y in ⋃ n, imagePart n, ENNReal.ofReal (D.derivativeWeight y) ∂planeArea := by
        rw [lintegral_iUnion (fun n => (himage n).1) hdisjImage]
        exact tsum_congr (fun n => (himage n).2.symm)
      _ ≤ _ := lintegral_mono_set hsub

private theorem displacement_le_area_deriv {η τ K : ℝ} {b X : ℂ}
    (hη : 0 < η) (hsmall : K * τ ≤ 1 / 2)
    (hfield : ∃ e : ℂ, ‖e‖ ≤ K * τ ∧ X = (1 + e) * (b / (η : ℂ))) :
    ‖b‖ ≤ 2 * η * ‖X‖ := by
  obtain ⟨e, he, rfl⟩ := hfield
  have htriangle := norm_sub_le (1 + e : ℂ) e
  rw [add_sub_cancel_right, norm_one] at htriangle
  have hlower : (1 / 2 : ℝ) ≤ ‖1 + e‖ := by linarith
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]
  calc
    ‖b‖ = 2 * η * ((1 / 2 : ℝ) * (‖b‖ / η)) := by field_simp
    _ ≤ 2 * η * (‖1 + e‖ * (‖b‖ / η)) := by gcongr

private theorem return_area_estimate {D : FlowDomain} {η M a b T δ c K : ℝ} {J : ℤ}
    {Φ₀ Φ : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (hη : 0 < η) (hτ : 0 ≤ D.τ) (hc : 0 < c) (hK : 0 ≤ K)
    (hstep : HasFlowStepExtension D η c)
    (hfield : ∀ z ∈ D.omegaLift, ‖D.Δ z‖ ≤ 2 * η * ‖RtFlowDataSpec.flowField η D.Δ z‖)
    (hbound : (∫⁻ z in D.flatRepresentatives,
      ENNReal.ofReal (D.derivativeWeight z) ∂planeArea) ≤ ENNReal.ofReal K)
    (hrect : FlowExtendedRectangle D η M a b T δ J Φ₀ Φ φ) :
    ReturnAreaEstimate D η (4 * c) K (flowRectangle M a b T) Φ := by
  obtain ⟨hΦ, hmaps, hderiv, _, hmid, hends, _⟩ := hrect
  obtain ⟨_, Λ, hΛ, hagree, _, herror⟩ := hstep
  refine ⟨Λ, hΛ, hagree, ?_⟩
  dsimp only
  let R := flowRectangle M a b T
  let middle : Set ℂ := Complex.re ⁻¹' Ico 0 T
  let W := fun w => D.derivativeWeight (Φ w) * ‖deriv Φ w‖ ^ 2
  let E := fun w => ‖(Λ ∘ D.project ∘ Φ) w‖
  let A := ∫⁻ z in D.flatRepresentatives, ENNReal.ofReal (D.derivativeWeight z) ∂planeArea
  have hR : MeasurableSet R := hΦ.1.measurableSet
  have hm : MeasurableSet middle := measurableSet_Ico.preimage Complex.continuous_re.measurable
  have hparts : R ∩ middle ∪ (R \ middle) = R := by
    ext x
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisj : Disjoint (R ∩ middle) (R \ middle) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hA : A < ∞ := hbound.trans_lt ENNReal.ofReal_lt_top
  have hW : (∫⁻ w in R, ENNReal.ofReal (W w) ∂planeArea) ≤ A + A := by
    rw [← hparts, lintegral_union (hR.diff hm) hdisj]
    exact add_le_add
      (area_projected_piece D (hR.inter hm) (fun w hw => hΦ.2 w hw.1)
        (fun w hw => hmaps hw.1) hmid)
      (area_projected_piece D (hR.diff hm) (fun w hw => hΦ.2 w hw.1)
        (fun w hw => hmaps hw.1) hends)
  have hhol : DiskSpec.HolomorphicOn R (Λ ∘ D.project ∘ Φ) := by
    refine ⟨hΦ.1, fun w hw => ?_⟩
    exact (hΛ.2 _ (Or.inl ⟨Φ w, hmaps hw, rfl⟩)).comp w
      ((area_project_differentiable D _).comp w (hΦ.2 w hw))
  have hEmeas : AEStronglyMeasurable E (planeArea.restrict R) := by
    have hcont : ContinuousOn (Λ ∘ D.project ∘ Φ) R :=
      fun w hw => (hhol.2 w hw).continuousAt.continuousWithinAt
    exact hcont.norm.aestronglyMeasurable hR
  have hWmeas : AEStronglyMeasurable W (planeArea.restrict R) := by
    have hΦc : ContinuousOn Φ R := fun w hw => (hΦ.2 w hw).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℂ Φ R := fun w hw => (hΦ.2 w hw).differentiableWithinAt
    have hdc := (hdiff.analyticOnNhd hΦ.1).deriv.continuousOn
    exact (((area_weight_continuous D).comp_continuousOn hΦc).mul
      (hdc.norm.pow 2)).aestronglyMeasurable hR
  have hWnonneg (w : ℂ) : 0 ≤ W w := mul_nonneg (area_weight_nonneg D _) (sq_nonneg _)
  have hiW : IntegrableOn W R planeArea :=
    (lintegral_ofReal_ne_top_iff_integrable hWmeas
      (Eventually.of_forall hWnonneg)).mp (ne_of_lt (hW.trans_lt (ENNReal.add_lt_top.mpr ⟨hA, hA⟩)))
  have hiA : IntegrableOn D.derivativeWeight D.flatRepresentatives planeArea :=
    (lintegral_ofReal_ne_top_iff_integrable
      (area_weight_continuous D).measurable.aestronglyMeasurable
      (Eventually.of_forall (area_weight_nonneg D))).mp hA.ne
  let q := 4 * c * η ^ 3 * D.τ
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpoint (w : ℂ) (hw : w ∈ R) : E w ≤ q * W w := by
    have hb := hfield (Φ w) (hmaps hw)
    rw [← (hderiv w hw).deriv] at hb
    calc
      E w ≤ c * η * D.τ * D.derivativeWeight (Φ w) * ‖D.Δ (Φ w)‖ ^ 2 :=
        herror (Φ w) (hmaps hw)
      _ ≤ c * η * D.τ * D.derivativeWeight (Φ w) * (2 * η * ‖deriv Φ w‖) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
          (mul_nonneg (by positivity) (area_weight_nonneg D _))
      _ = q * W w := by dsimp [q, W]; ring
  have hiqW : IntegrableOn (fun w => q * W w) R planeArea := hiW.const_mul q
  have hiE : IntegrableOn E R planeArea := hiqW.mono' hEmeas <| by
    filter_upwards [ae_restrict_mem hR] with w hw
    simpa only [Real.norm_of_nonneg (show 0 ≤ E w from norm_nonneg _)] using hpoint w hw
  have hrealW : (∫ w in R, W w ∂planeArea) ≤
      2 * (∫ z in D.flatRepresentatives, D.derivativeWeight z ∂planeArea) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hWnonneg) hiW.1,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (area_weight_nonneg D)) hiA.1,
      two_mul A.toReal, ← ENNReal.toReal_add hA.ne hA.ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hA, hA⟩).ne hW
  have hfirst : (∫ w in R, E w ∂planeArea) ≤ q * (∫ w in R, W w ∂planeArea) := by
    have h := setIntegral_mono_on hiE hiqW hR hpoint
    rwa [integral_const_mul] at h
  have hsecond : q * (∫ w in R, W w ∂planeArea) ≤
      q * (2 * (∫ z in D.flatRepresentatives, D.derivativeWeight z ∂planeArea)) :=
    mul_le_mul_of_nonneg_left hrealW hq
  have hAreal : (∫ z in D.flatRepresentatives, D.derivativeWeight z ∂planeArea) ≤ K := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (area_weight_nonneg D)) hiA.1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hK)
  refine ⟨hhol, hiE, hiW, hiA, hfirst, ?_, hAreal, ?_⟩
  · convert hsecond using 1
    dsimp [q]
    ring
  · calc
      _ ≤ q * (2 * (∫ z in D.flatRepresentatives, D.derivativeWeight z ∂planeArea)) :=
        hfirst.trans hsecond
      _ ≤ q * (2 * K) := by gcongr
      _ = _ := by dsimp [q]; ring


universe u

theorem flowArea_conditional (rectangle : RtRectangleSpec.rtRectangle_type.{u}) :
    AreaSpec.flowArea_type.{u} := by
  intro ι l hl D η M σ p inverse U hM hη hbounds hstep hinitial hperiod hends
  obtain ⟨c, hc, hstep⟩ := hstep
  obtain ⟨_, hτlim, K, hK, hbounds⟩ := hbounds
  obtain ⟨_, Kfield, hKfield, hfield⟩ := hperiod.2
  have hsmall : ∀ᶠ i in l, Kfield * (D i).τ ≤ 1 / 2 := by
    have ht : Tendsto (fun i => Kfield * (D i).τ) l (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hτlim (a := Kfield)
    exact ((tendsto_order.mp ht).2 _ (by norm_num)).mono fun _ hi => hi.le
  have hestimate : ∀ᶠ i in l, ∀ a b T δ J Φ₀ Φ φ,
      FlowExtendedRectangle (D i) (η i) M a b T δ J Φ₀ Φ φ →
      ReturnAreaEstimate (D i) (η i) (4 * c) K (flowRectangle M a b T) Φ := by
    filter_upwards [hη.1, hbounds, hstep, hfield, hsmall] with i hiη hb hs hf hsm
    rcases hb with ⟨hne, hcollar, hcap, hderiv, harea⟩
    obtain ⟨cap, hcapmem⟩ := hne
    have hcapPt := (hcap cap hcapmem).1 0 (by simp)
    have htau : 0 ≤ (D i).τ :=
      nonneg_of_mul_nonneg_right
        ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
          (hderiv _ hcapPt).2.1) hK
    intro a b T δ J Φ₀ Φ φ hr
    refine return_area_estimate hiη htau hc hK.le hs (fun z hz => ?_) harea hr
    exact displacement_le_area_deriv hiη hsm (hf z (hcollar hz)).1
  refine ⟨4 * c, by positivity, K, hK, ?_, hestimate, ?_⟩
  · simpa only [mul_zero] using
      tendsto_const_nhds.mul hτlim (a := 2 * (4 * c) * K)
  · obtain ⟨a, b, hI, F, T, δ, hδ, hreturn⟩ :=
      rectangle l D η M σ p inverse U hM hinitial hperiod hends
    refine ⟨a, b, hI, F, T, δ, hδ, ?_⟩
    refine (hreturn.and_eventually hestimate).mono ?_
    intro i hi
    obtain ⟨⟨hF, hd, hfirst, J, Φ, hrect⟩, hest⟩ := hi
    exact ⟨hF, hd, hfirst, J, Φ, hrect, hest _ _ _ _ _ _ _ _ hrect⟩

theorem flowArea : AreaSpec.flowArea_type.{u} :=
  flowArea_conditional rtRectangle

end YeChenII
