import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOnestep
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlowBounds
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCoeff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Clopen

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology

namespace YeChenII

open RtFlowDataSpec RtFlowBoundsSpec
open RtOnestepSpec (RegularTimeChart FlowOneStep)

abbrev flowStepTime : RtOnestepSpec.flowStepTime_type := RtOnestepSpec.flowStepTime

private abbrev J := Icc (0 : ℝ) 1

private theorem collar_ball {D : RtFlowDataSpec.FlowDomain} {z : ℂ} (hz : z ∈ D.omegaLift) :
    ball z (1 / 4) ⊆ flowCollar D := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  cases D with
  | disk W Δ =>
    change z ∈ ball (0 : ℂ) 1 at hz
    rw [mem_ball_zero_iff] at hz
    change y ∈ ball (0 : ℂ) (5 / 4)
    rw [mem_ball_zero_iff]
    have h := norm_add_le (y - z) z
    rw [sub_add_cancel] at h
    linarith
  | cylinder C =>
    change C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
      ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper at hz
    simp only [add_zero, sub_zero] at hz
    change C.truncatedHeights.lower < ((y.im + 1 / 4 : ℝ) : EReal) ∧
      ((y.im - 1 / 4 : ℝ) : EReal) < C.truncatedHeights.upper
    have hi := (Complex.abs_im_le_norm (y - z)).trans_lt hy
    rw [Complex.sub_im, abs_lt] at hi
    exact ⟨hz.1.trans_le (EReal.coe_le_coe_iff.mpr (by linarith [hi.1])),
      (EReal.coe_le_coe_iff.mpr (by linarith [hi.2])).trans_lt hz.2⟩

private theorem flowCoefficientBounds :
    ∃ M > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ 1 / 8 ∧ δ ≤ 1 / (8 * M) ∧
      ∀ u : ℂ, ‖u‖ < δ → ‖flowPhi u - 1‖ ≤ 1 / 8 ∧ ‖flowPsi u‖ ≤ M := by
  have h0 : (0 : ℂ) ∈ ball 0 (1 / 2) := mem_ball_self (by norm_num)
  have hp := (flowCoefficientsAnalytic.1 0 h0).continuousAt
  have hq := (flowCoefficientsAnalytic.2 0 h0).continuousAt
  have ep := (Metric.tendsto_nhds.mp hp (1 / 8) (by norm_num))
  have eq := (Metric.tendsto_nhds.mp hq 1 zero_lt_one)
  obtain ⟨d, hd, h⟩ := eventually_nhds_iff_ball.mp (ep.and eq)
  let M := ‖flowPsi 0‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, min d (min (1 / 8) (1 / (8 * M))), ?_, ?_, ?_, ?_⟩
  · exact lt_min hd (lt_min (by norm_num) (by positivity))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  intro u hu
  have hu' : u ∈ ball 0 d := mem_ball_zero_iff.mpr (hu.trans_le (min_le_left _ _))
  obtain ⟨hpu, hqu⟩ := h u hu'
  rw [dist_eq_norm, show RtFlowDataSpec.flowPhi 0 = 1 by simp [RtFlowDataSpec.flowPhi]] at hpu
  rw [dist_eq_norm] at hqu
  refine ⟨hpu.le, ?_⟩
  have htri := norm_add_le (flowPsi u - flowPsi 0) (flowPsi 0)
  rw [sub_add_cancel] at htri
  dsimp [M]
  linarith

private theorem timeForm_analytic {Δ : ℂ → ℂ} {η : ℝ} {y : ℂ}
    (hΔ : AnalyticAt ℂ Δ y) (hy : Δ y ≠ 0) (hd : ‖deriv Δ y‖ < 1 / 2) :
    AnalyticAt ℂ (flowTimeForm η Δ) y := by
  have hu := mem_ball_zero_iff.mpr hd
  have hp := (flowCoefficientsAnalytic.1 _ hu).comp hΔ.deriv
  have hq := (flowCoefficientsAnalytic.2 _ hu).comp hΔ.deriv
  exact analyticAt_const.mul ((hp.div hΔ hy).add (hq.mul (by simpa only [iteratedDeriv_eq_iterate] using hΔ.iterated_deriv 2)))

private theorem flowField_analytic {Δ : ℂ → ℂ} {η : ℝ} {y : ℂ}
    (hΔ : AnalyticAt ℂ Δ y) (hy : Δ y ≠ 0) (hd : ‖deriv Δ y‖ < 1 / 2)
    (hω : flowTimeForm η Δ y ≠ 0) :
    AnalyticAt ℂ (flowField η Δ) y := by
  apply ((timeForm_analytic hΔ hy hd).inv hω).congr
  filter_upwards [hΔ.continuousAt.eventually_ne hy] with x hx
  simp [RtFlowDataSpec.flowField, hx]

private theorem segment_norm (Δ : ℂ → ℂ) (z : ℂ) {t : ℝ} (ht : t ∈ J) :
    ‖flowSegment Δ z t - z‖ ≤ ‖Δ z‖ := by
  simp only [RtFlowDataSpec.flowSegment, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The integrand divided by the time step is uniformly close to one, even
for segments whose length tends to zero faster than the displacement bounds. -/
private theorem segmentFormBound {η M : ℝ} {Δ : ℂ → ℂ} {z y : ℂ}
    (hη : 0 < η) (hM : 0 < M) (hb : Δ z ≠ 0) (hbSize : ‖Δ z‖ ≤ 1)
    (hchange : ‖Δ y - Δ z‖ ≤ (1 / 8) * ‖Δ z‖)
    (hp : ‖flowPhi (deriv Δ y) - 1‖ ≤ 1 / 8)
    (hq : ‖flowPsi (deriv Δ y)‖ ≤ M)
    (hdd : ‖iteratedDeriv 2 Δ y‖ ≤ 1 / (8 * M)) :
    Δ y ≠ 0 ∧ flowTimeForm η Δ y ≠ 0 ∧
      ‖flowTimeForm η Δ y * Δ z‖ ≤ (3 / 2) * η := by
  have hbl : 0 < ‖Δ z‖ := norm_pos_iff.mpr hb
  have htri := norm_sub_norm_le (Δ z) (Δ y)
  rw [← norm_neg (Δ y - Δ z), neg_sub] at hchange
  have hlow : (7 / 8) * ‖Δ z‖ ≤ ‖Δ y‖ := by linarith
  have had : 0 < ‖Δ y‖ := lt_of_lt_of_le (by positivity) hlow
  have hy := norm_pos_iff.mp had
  let p := flowPhi (deriv Δ y)
  let q := flowPsi (deriv Δ y) * iteratedDeriv 2 Δ y * Δ z
  have hqsmall : ‖q‖ ≤ 1 / 8 := by
    dsimp [q]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (M * (1 / (8 * M))) * 1 := by gcongr
      _ = _ := by field_simp
  have hpRatio : ‖p / Δ y * Δ z - 1‖ ≤ 2 / 7 := by
    rw [show p / Δ y * Δ z - 1 = ((p - 1) * Δ z + (Δ z - Δ y)) / Δ y by
      field_simp; ring, norm_div, div_le_iff₀ had]
    calc
      _ ≤ ‖(p - 1) * Δ z‖ + ‖Δ z - Δ y‖ := norm_add_le _ _
      _ ≤ (1 / 8) * ‖Δ z‖ + (1 / 8) * ‖Δ z‖ := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) hchange
      _ ≤ _ := by linarith
  have hclose : ‖p / Δ y * Δ z + q - 1‖ ≤ 1 / 2 := by
    rw [show p / Δ y * Δ z + q - 1 = (p / Δ y * Δ z - 1) + q by ring]
    linarith [norm_add_le (p / Δ y * Δ z - 1) q]
  have heq : flowTimeForm η Δ y * Δ z = (η : ℂ) * (p / Δ y * Δ z + q) := by
    change (η : ℂ) * (p / Δ y + flowPsi (deriv Δ y) * iteratedDeriv 2 Δ y) * Δ z = _
    dsimp [q]
    ring
  refine ⟨hy, ?_, ?_⟩
  · intro hzero
    have hh : p / Δ y * Δ z + q = 0 := by
      rw [hzero, zero_mul] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left (Complex.ofReal_ne_zero.mpr hη.ne')
    rw [hh] at hclose
    norm_num at hclose
  · rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, mul_comm η]
    apply mul_le_mul_of_nonneg_right _ hη.le
    have h := norm_add_le (p / Δ y * Δ z + q - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith

private theorem segment_hasDerivAt (Δ : ℂ → ℂ) (z : ℂ) (t : ℝ) :
    HasDerivAt (flowSegment Δ z) (Δ z) t := by
  have hd : HasDerivAt (fun s : ℂ => z + s * Δ z) (Δ z) (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).mul_const (Δ z)).const_add z)
  exact hd.comp_ofReal

private theorem stepIntegral_derivative_near {k : ℝ → ℂ} {t : ℝ}
    (hi : IntervalIntegrable k volume 0 t) (hc : ∀ᶠ u in 𝓝 t, ContinuousAt k u) :
    ∀ᶠ u in 𝓝 t, HasDerivAt (fun v : ℝ => ∫ x in (0 : ℝ)..v, k x) (k u) u := by
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.mp hc
  have ht : t ∈ ball t r := mem_ball_self hr
  have hon : ContinuousOn k (ball t r) := fun u hu => (h u hu).continuousWithinAt
  filter_upwards [ball_mem_nhds t hr] with u hu
  have htu : uIcc t u ⊆ ball t r := by
    rw [← segment_eq_uIcc]
    exact (convex_ball t r).segment_subset ht hu
  apply intervalIntegral.integral_hasDerivAt_right
    (hi.trans ((hon.mono htu).intervalIntegrable))
    (hon.stronglyMeasurableAtFilter isOpen_ball u hu) (h u hu)

/-- Local ODE uniqueness at every meeting point makes the coincidence locus
both open and closed in the time interval. -/
private theorem eqOn_of_stepODE {a : ℝ → ℂ} {X : ℂ → ℂ} {f g : ℝ → ℂ}
    (ha : ∀ t ∈ J, ContinuousAt a t)
    (hX : ∀ t ∈ J, AnalyticAt ℂ X (g t))
    (hf : ∀ t ∈ J, ∀ᶠ u in 𝓝 t, HasDerivAt f (a u * X (f u)) u)
    (hg : ∀ t ∈ J, ∀ᶠ u in 𝓝 t, HasDerivAt g (a u * X (g u)) u)
    (h₀ : f 0 = g 0) : EqOn f g J := by
  have hfc : ∀ t ∈ J, ContinuousAt f t := fun t ht => (hf t ht).self_of_nhds.continuousAt
  have hgc : ∀ t ∈ J, ContinuousAt g t := fun t ht => (hg t ht).self_of_nhds.continuousAt
  let A : Set J := {t | f t = g t}
  have hclosed : IsClosed A := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp fun t ht => (hfc t ht).continuousWithinAt)
    (continuousOn_iff_continuous_domRestrict.mp fun t ht => (hgc t ht).continuousWithinAt)
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have heq : f (t : ℝ) = g (t : ℝ) := ht
    obtain ⟨K, V, hV, hLip⟩ := (hX t t.property).contDiffAt (n := 1) |>.exists_lipschitzOnWith
    let B : NNReal := ‖a (t : ℝ)‖₊ + 1
    have hB : ∀ᶠ u in 𝓝 (t : ℝ), ‖a u‖₊ ≤ B := by
      have hlt : ‖a (t : ℝ)‖₊ < B := by simp [B]
      have hnear : ∀ᶠ u in 𝓝 (t : ℝ), ‖a u‖₊ < B :=
        (ha t t.property).nnnorm (gt_mem_nhds hlt)
      exact hnear.mono fun _ h => h.le
    have hL : ∀ᶠ u in 𝓝 (t : ℝ), LipschitzOnWith (B * K) (fun x => a u * X x) V := by
      filter_upwards [hB] with u hu
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hxy := hLip.dist_le_mul x hx y hy
      simp only [dist_eq_norm] at hxy ⊢
      rw [← mul_sub, norm_mul, NNReal.coe_mul, mul_assoc]
      calc
        _ ≤ (B : ℝ) * ‖X x - X y‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hxy B.coe_nonneg
    have hfv : ∀ᶠ u in 𝓝 (t : ℝ), f u ∈ V :=
      hfc t t.property (by simpa only [heq] using hV)
    have hgv : ∀ᶠ u in 𝓝 (t : ℝ), g u ∈ V := hgc t t.property hV
    have hlocal := ODE_solution_unique_of_eventually hL
      ((hf t t.property).and hfv) ((hg t t.property).and hgv) heq
    exact continuous_subtype_val.continuousAt hlocal
  let : PreconnectedSpace J :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc (0 : ℝ) 1).isPreconnected
  have hall : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨⟨0, by simp [J]⟩, h₀⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : J) ∈ A := hall.symm ▸ mem_univ _
  exact hmem

private theorem stepAt {D : RtFlowDataSpec.FlowDomain} {η ρ M δ : ℝ}
    {R : Set ℂ} {Φ : ℂ → ℂ} (hη : 0 < η) (hρ : 2 * η ≤ ρ)
    (hM : 0 < M) (hδ : δ ≤ 1 / 8) (hδ' : δ ≤ 1 / (8 * M))
    (hcoeff : ∀ u : ℂ, ‖u‖ < δ → ‖flowPhi u - 1‖ ≤ 1 / 8 ∧ ‖flowPsi u‖ ≤ M)
    (han : AnalyticOnNhd ℂ D.Δ D.displacementDomain)
    (hsmall : ∀ y ∈ flowCollar D, y ∈ D.displacementDomain ∧
      ‖D.Δ y‖ < δ ∧ ‖deriv D.Δ y‖ < δ ∧ ‖iteratedDeriv 2 D.Δ y‖ < δ)
    (hΦ : RegularTimeChart D η R Φ) (w : ℂ) (hw : ball w ρ ⊆ R) :
    let z := Φ w
    let γ := flowStepTime η D.Δ w z
    z ∈ flowStepErrorDomain D ∧ MapsTo γ J (ball w (2 * η)) ∧
      ball w (2 * η) ⊆ R ∧
      (∀ t ∈ J, Φ (γ t) = flowSegment D.Δ z t) ∧
      D.lift z = Φ (w + (η : ℂ) + flowStepError η D.Δ z) := by
  let z := Φ w
  let g := flowSegment D.Δ z
  let k := fun t : ℝ => flowTimeForm η D.Δ (g t) * D.Δ z
  let γ := flowStepTime η D.Δ w z
  have hwR : w ∈ R := hw (mem_ball_self (by linarith))
  obtain ⟨hz, hb, _⟩ := hΦ w hwR
  have hcol : ball z (1 / 4) ⊆ flowCollar D := collar_ball hz
  have hzb : z ∈ ball z (1 / 4) := mem_ball_self (by norm_num)
  have hbsize := (hsmall z (hcol hzb)).2.1
  have hseg : MapsTo g J (ball z (1 / 4)) := by
    intro t ht
    rw [mem_ball, dist_eq_norm]
    exact (segment_norm D.Δ z ht).trans_lt (hbsize.trans_le (by linarith))
  have hsData : ∀ t ∈ J, AnalyticAt ℂ D.Δ (g t) ∧
      ‖deriv D.Δ (g t)‖ < 1 / 2 ∧ D.Δ (g t) ≠ 0 ∧
      flowTimeForm η D.Δ (g t) ≠ 0 ∧ ‖k t‖ ≤ (3 / 2) * η := by
    intro t ht
    have hy := hseg ht
    obtain ⟨hyU, _, hd, hdd⟩ := hsmall (g t) (hcol hy)
    have hchange := (convex_ball z (1 / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (han x (hsmall x (hcol hx)).1).differentiableAt)
      (fun x hx => (hsmall x (hcol hx)).2.2.1.le.trans hδ) hzb hy
    obtain ⟨hp, hq⟩ := hcoeff _ hd
    exact ⟨han _ hyU, hd.trans_le (by linarith),
      segmentFormBound hη hM hb (hbsize.le.trans (by linarith))
        (hchange.trans (mul_le_mul_of_nonneg_left (segment_norm D.Δ z ht) (by norm_num)))
        hp hq (hdd.le.trans hδ')⟩
  have hgCont : Continuous g := continuous_iff_continuousAt.mpr
    (fun t => (segment_hasDerivAt D.Δ z t).continuousAt)
  have hω : ∀ t ∈ J, AnalyticAt ℂ (flowTimeForm η D.Δ) (g t) := by
    intro t ht
    obtain ⟨ha, hd, hn, _, _⟩ := hsData t ht
    exact timeForm_analytic ha hn hd
  have hkNear : ∀ t ∈ J, ∀ᶠ u in 𝓝 t, ContinuousAt k u := by
    intro t ht
    have hnear : ∀ᶠ u in 𝓝 t, AnalyticAt ℂ (flowTimeForm η D.Δ) (g u) :=
      hgCont.continuousAt (hω t ht).eventually_analyticAt
    filter_upwards [hnear] with u hu
    exact (hu.continuousAt.comp hgCont.continuousAt).mul continuousAt_const
  have hkCont : ∀ t ∈ J, ContinuousAt k t := fun t ht => (hkNear t ht).self_of_nhds
  have hγDeriv : ∀ t ∈ J, ∀ᶠ u in 𝓝 t, HasDerivAt γ (k u) u := by
    intro t ht
    have hi : IntervalIntegrable k volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1
        (fun u hu => (hkCont u ⟨hu.1, hu.2.trans ht.2⟩).continuousWithinAt)
    filter_upwards [stepIntegral_derivative_near hi (hkNear t ht)] with u hu
    exact hu.const_add w
  have hγ : MapsTo γ J (ball w (2 * η)) := by
    intro t ht
    rw [mem_ball, dist_eq_norm]
    change ‖w + (∫ s : ℝ in (0 : ℝ)..t, k s) - w‖ < _
    rw [add_sub_cancel_left]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (C := (3 / 2) * η)
      (fun s hs => (hsData s (by
        rw [uIoc_of_le ht.1] at hs
        exact ⟨hs.1.le, hs.2.trans ht.2⟩)).2.2.2.2)
    rw [sub_zero, abs_of_nonneg ht.1] at hbound
    exact hbound.trans_lt (by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr ht.2)])
  have hball : ball w (2 * η) ⊆ R := (ball_subset_ball hρ).trans hw
  have hγzero : γ 0 = w := by simp [γ, RtOnestepSpec.flowStepTime]
  have hode : EqOn (Φ ∘ γ) g J := by
    apply eqOn_of_stepODE (a := k) (X := flowField η D.Δ) hkCont
    · intro t ht
      obtain ⟨ha, hd, hn, hne, _⟩ := hsData t ht
      exact flowField_analytic ha hn hd hne
    · intro t ht
      have hnear : ∀ᶠ u in 𝓝 t, γ u ∈ ball w (2 * η) :=
        (hγDeriv t ht).self_of_nhds.continuousAt (isOpen_ball.mem_nhds (hγ ht))
      filter_upwards [hnear, hγDeriv t ht] with u hu hdu
      simpa only [Function.comp_apply, mul_comm] using ((hΦ (γ u) (hball hu)).2.2.comp u hdu)
    · intro t ht
      obtain ⟨ha, _, hn, hne, _⟩ := hsData t ht
      have hnear₁ : ∀ᶠ u in 𝓝 t, D.Δ (g u) ≠ 0 :=
        hgCont.continuousAt (ha.continuousAt.eventually_ne hn)
      have hnear₂ : ∀ᶠ u in 𝓝 t, flowTimeForm η D.Δ (g u) ≠ 0 :=
        hgCont.continuousAt ((hω t ht).continuousAt.eventually_ne hne)
      filter_upwards [hnear₁, hnear₂] with u hu hnu
      have hcancel : k u * flowField η D.Δ (g u) = D.Δ z := by
        change (flowTimeForm η D.Δ (g u) * D.Δ z) *
          RtFlowDataSpec.flowField η D.Δ (g u) = _
        rw [RtFlowDataSpec.flowField, ite_eq_right hu, mul_right_comm, mul_inv_cancel₀ hnu, one_mul]
      rw [hcancel]
      exact segment_hasDerivAt D.Δ z u
    · simp [Function.comp_apply, hγzero, g, RtFlowDataSpec.flowSegment, z]
  refine ⟨⟨hz, fun t ht => ⟨(hsmall _ (hcol (hseg ht))).1, (hsData t ht).2.2.1⟩⟩,
    hγ, hball, hode, ?_⟩
  have hend := hode (show (1 : ℝ) ∈ J by simp [J])
  have htime : γ 1 = w + (η : ℂ) + flowStepError η D.Δ z := by
    change w + _ = w + (η : ℂ) + (_ - (η : ℂ))
    abel
  change Φ (γ 1) = g 1 at hend
  rw [htime] at hend
  exact (by simpa [g, RtFlowDataSpec.flowSegment, RtFlowDataSpec.FlowDomain.lift,
    RtFlowDataSpec.flowLift] using hend.symm)

theorem flowOneStep : RtOnestepSpec.flowOneStep_type := by
  intro ι l D η R Φ hη hb han hΦ ρ hρ
  obtain ⟨M, hM, δ, hδ, hδ₁, hδ₂, hcoeff⟩ := flowCoefficientBounds
  obtain ⟨K, hK, hbounds⟩ := hb.2.2
  have hτ : ∀ᶠ i in l, (D i).τ < δ / K :=
    hb.2.1 (gt_mem_nhds (div_pos hδ hK))
  have hηnear : ∀ᶠ i in l, η i < ρ / 2 :=
    hη.2 (gt_mem_nhds (by positivity))
  filter_upwards [hη.1, hηnear, hτ, hbounds, han, hΦ] with i hiη hiρ hiτ hiB hiAn hiΦ
  have hKτ : K * (D i).τ < δ := by
    have := (lt_div_iff₀ hK).mp hiτ
    simpa [mul_comm] using this
  apply stepAt hiη (by linarith) hM hδ₁ hδ₂ hcoeff hiAn _ hiΦ
  intro y hy
  obtain ⟨hyU, h₁, h₂⟩ := hiB.2.2.2.1 y hy
  have hw : (D i).derivativeWeight y ≤ 1 :=
    (flowDerivativeWeightComparison (D i) y y 0 (by simp)).2.1
  have hpos : 0 ≤ K * (D i).τ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h₁
  refine ⟨hyU (mem_closedBall_self (by norm_num)),
    (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (h₁.trans_lt hKτ),
    (le_add_of_nonneg_left (norm_nonneg _)).trans_lt (h₁.trans_lt hKτ), ?_⟩
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt
    (h₂.trans_lt ((mul_le_of_le_one_right hpos hw).trans_lt hKτ))

private theorem displacement_analytic {Δ : ℂ → ℂ} {U : Set ℂ}
    (hL : DiskSpec.HolomorphicOn U (fun z => z + Δ z)) :
    AnalyticOnNhd ℂ Δ U := by
  apply DifferentiableOn.analyticOnNhd _ hL.1
  intro z hz
  have h := (hL.2 z hz).sub (differentiableAt_id (𝕜 := ℂ) (x := z))
  have hD : DifferentiableAt ℂ Δ z := by simpa using h
  exact hD.differentiableWithinAt

theorem diskFlowOneStep : RtOnestepSpec.diskFlowOneStep_type := by
  intro ι l f h W Δ η R Φ hInput hΦ
  apply flowOneStep l _ η R Φ hInput.1 (diskFlowBounds l f h W Δ η hInput) _ hΦ
  filter_upwards [hInput.2.1] with i hi
  exact displacement_analytic hi.2.2.1

theorem cylinderFlowOneStep : RtOnestepSpec.cylinderFlowOneStep_type := by
  intro ι l r C η mStar R Φ hInput hΦ
  apply flowOneStep l _ η R Φ hInput.1 (cylinderFlowBounds l r C η mStar hInput).1 _ hΦ
  filter_upwards [hInput.2.1.1] with i hi
  exact displacement_analytic hi.2.2.2.2.1.1

end YeChenII
