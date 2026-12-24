import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTrack
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FlowExist

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace YeChenII.RtTrack

open RtTrackSpec
open DiskSpec (finiteChart)
open RtCylDataSpec

private theorem prefixOnRadius (r : CylinderReturn) (w : ℂ) (hr : 0 < r.radius w)
    (a : ℕ) (ha : a ≤ r.h) :
    MapsTo (r.iterate a) (ball w (r.radius w)) finiteChart.source ∧
      DiskSpec.UnivalentOn (ball w (r.radius w)) (r.finiteIterate a) :=
  iterateUnivalenceRadius_prefix_univalent r.affineMap.map r.h
    r.affineMap.degree_ge_two r.affineMap.infinity_critical
    (Nat.succ_le_of_lt (lt_trans r.times.1 r.times.2)) w hr a ha

theorem distortion : Distortion := by
  obtain ⟨K, hK, hKoebe⟩ := koebeHalfDiskQuotients
  refine ⟨100 * (200*K + 1), 1/200, by positivity, by norm_num, ?_⟩
  intro r α w hα hsmall hd hr hder u hu
  let d := r.displacement w
  let G := r.finiteIterate r.k
  let R := r.radius w
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hR : 0 < R := by
    by_contra! hh
    exact (not_lt_of_ge (hr.trans (mul_nonpos_of_nonneg_of_nonpos hα.le hh))) hdpos
  obtain ⟨hfin, hG⟩ := prefixOnRadius r w hR r.k r.times.2.le
  have hw : w ∈ closedBall w (R/2) := mem_closedBall_self (by positivity)
  have hsub : closedBall w (R/2) ⊆ ball w R :=
    closedBall_subset_ball (by linarith)
  have hD (z : ℂ) (hz : z ∈ closedBall w (R/2)) :
      HasDerivAt r.displacement (deriv G z - 1) z :=
    (hG.1.2 z (hsub hz)).hasDerivAt.sub (hasDerivAt_id z)
  have hcenter : ‖deriv G w - 1‖ ≤ α := by rwa [← (hD w hw).deriv]
  have hGcenter : ‖deriv G w‖ ≤ 2 := by
    have h := norm_sub_le (deriv G w - 1) (-1 : ℂ)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at h
    linarith
  have hGne : deriv G w ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg, norm_one] at hcenter
    linarith
  have hbound (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) 100) :
      w + d*v ∈ closedBall w (R/2) ∧ ‖deriv G (w + d*v) - 1‖ ≤ (200*K + 1)*α := by
    have hv' : ‖v‖ ≤ 100 := by simpa [mem_closedBall, dist_zero_right] using hv
    have hdist : ‖w + d*v - w‖ ≤ 100*α*R := by
      rw [add_sub_cancel_left, norm_mul]
      calc
        ‖d‖ * ‖v‖ ≤ (α*R)*100 :=
          mul_le_mul hr hv' (norm_nonneg _) (mul_nonneg hα.le hR.le)
        _ = _ := by ring
    have hs : w + d*v ∈ closedBall w (R/2) := by
      rw [mem_closedBall, dist_eq_norm]
      refine hdist.trans ?_
      linarith [mul_le_mul_of_nonneg_right hsmall.le hR.le]
    have hk := (hKoebe G w R hR hG (w + d*v) hs w hw).1
    rw [← div_self hGne, ← sub_div, norm_div] at hk
    have hk' := (div_le_iff₀ (norm_pos_iff.mpr hGne)).mp hk
    have hdiv : ‖w + d*v - w‖ / R ≤ 100*α := (div_le_iff₀ hR).mpr hdist
    refine ⟨hs, ?_⟩
    calc
      ‖deriv G (w + d*v) - 1‖ ≤
          ‖deriv G (w + d*v) - deriv G w‖ + ‖deriv G w - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (K * (100*α))*2 + α := by
        exact add_le_add (hk'.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hdiv hK.le) hGcenter
          (norm_nonneg _) (by positivity))) hcenter
      _ = _ := by ring
  have hnormalized (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) 100) :
      HasDerivAt (normalizedDisplacement r w) (deriv G (w+d*v) - 1) v := by
    have he := ((hD _ (hbound v hv).1).comp v
      ((hasDerivAt_const v w).add ((hasDerivAt_id v).const_mul d))).div_const d
    change HasDerivAt (fun x => r.displacement (w + d*x) / d) _ v
    convert he using 1
    · rfl
    · rw [mul_one, zero_add, mul_div_cancel_right₀ _ (show d ≠ 0 from hd)]
  have hzero : (0 : ℂ) ∈ closedBall 0 100 := mem_closedBall_self (by norm_num)
  have hn0 : normalizedDisplacement r w 0 = 1 := by
    simp [normalizedDisplacement, hd]
  have hval := (convex_closedBall (0 : ℂ) 100).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hnormalized v hv).hasDerivWithinAt)
    (fun v hv => (hbound v hv).2) hzero hu
  have hu' : ‖u‖ ≤ 100 := by simpa [mem_closedBall, dist_zero_right] using hu
  refine ⟨hfin (hsub (hbound u hu).1), ?_, ?_⟩
  · rw [hn0, sub_zero] at hval
    calc
      _ ≤ _ := hval
      _ ≤ ((200*K + 1)*α)*100 :=
        mul_le_mul_of_nonneg_left hu' (by positivity)
      _ = _ := by ring
  · rw [(hnormalized u hu).deriv]
    exact (hbound u hu).2.trans (by nlinarith [show 0 ≤ (200*K+1)*α by positivity])


/-- The distortion estimate on the complete stopped time interval, including
both endpoints when they are finite. -/
theorem distortionAlongTrack :
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      ∀ (r : CylinderReturn) (α τ : ℝ) (T : CylinderTrajectory),
        0 < α → α < α₀ → StoppedCylinderCurve r α τ T → CylinderStopEndpoints r α τ T →
        ∀ t ∈ T.time.withEnds, ∀ u ∈ closedBall (0 : ℂ) 100,
          r.iterate r.k (T.w t + T.d r t * u) ∈ finiteChart.source ∧
          ‖normalizedDisplacement r (T.w t) u - 1‖ ≤ C * α ∧
          ‖deriv (normalizedDisplacement r (T.w t)) u‖ ≤ C * α := by
  obtain ⟨C, α₀, hC, hα₀, hdist⟩ := distortion
  refine ⟨C, α₀, hC, hα₀, ?_⟩
  intro r α τ T ha ha' hcurve hends t ht
  have hweak : T.d r t ≠ 0 ∧ ‖T.d r t‖ ≤ α * r.radius (T.w t) ∧
      ‖deriv r.displacement (T.w t)‖ ≤ α := by
    have hl : T.time.lower ≤ (t : EReal) := ht.1
    have hr : (t : EReal) ≤ T.time.upper := ht.2
    rcases hl.lt_or_eq with hl | hl
    · rcases hr.lt_or_eq with hr | hr
      · obtain ⟨_, hd, hratio, _, hder, _⟩ := hcurve.2.1 t ⟨hl, hr⟩
        exact ⟨hd, hratio.le, hder.le⟩
      · obtain ⟨_, _, hd, _, hratio, _, hder, _⟩ := hends .upper t hr.symm
        exact ⟨hd, hratio, hder⟩
    · obtain ⟨_, _, hd, _, hratio, _, hder, _⟩ := hends .lower t hl
      exact ⟨hd, hratio, hder⟩
  exact hdist r α (T.w t) ha ha' hweak.1 hweak.2.1 hweak.2.2

private theorem radiusContinuous (r : CylinderReturn) : Continuous r.radius :=
  (iterateUnivalenceRadius_lipschitz r.affineMap.map r.h
    r.affineMap.degree_ge_two r.affineMap.infinity_critical
    (Nat.succ_le_of_lt (lt_trans r.times.1 r.times.2))).continuous

private theorem analyticDisplacement (r : CylinderReturn) (w : ℂ) (hr : 0 < r.radius w) :
    AnalyticAt ℂ r.displacement w := by
  have hG := (prefixOnRadius r w hr r.k r.times.2.le).2.1
  have h : DifferentiableOn ℂ (r.finiteIterate r.k) (ball w (r.radius w)) :=
    fun z hz => (hG.2 z hz).differentiableWithinAt
  exact (h.analyticAt (ball_mem_nhds _ hr)).sub analyticAt_id

private theorem stopOpen (r : CylinderReturn) (α τ : ℝ)
    (hα : 0 < α) (hsmall : α < 1/200) :
    IsOpen {w | CylinderStopTests r α τ w} := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨_, hd, hratio, _, hder, b, hb, hlong⟩ := hw
  have hr : 0 < r.radius w :=
    pos_of_mul_pos_right ((norm_nonneg _).trans_lt hratio) hα.le
  have ha := analyticDisplacement r w hr
  have hp : ∀ᶠ z in 𝓝 w, 0 < r.radius z :=
    (radiusContinuous r).continuousAt.eventually (lt_mem_nhds hr)
  have hn : ∀ᶠ z in 𝓝 w, r.displacement z ≠ 0 :=
    ha.continuousAt.eventually (isOpen_ne.mem_nhds hd)
  have hrat : ∀ᶠ z in 𝓝 w, ‖r.displacement z‖ < α * r.radius z :=
    ha.continuousAt.norm.eventually_lt (continuousAt_const.mul (radiusContinuous r).continuousAt)
      hratio
  have hj : ∀ᶠ z in 𝓝 w, ‖deriv r.displacement z‖ < α :=
    ha.deriv.continuousAt.norm.eventually (gt_mem_nhds hder)
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  have hbne : ∀ᶠ z in 𝓝 w, b' < τ * ‖r.displacement z‖ :=
    (continuousAt_const.mul ha.continuousAt.norm).eventually (lt_mem_nhds hb')
  let H : ℂ × ℂ → ℂ := fun q => q.1 + r.displacement q.1 * q.2
  let N : Set (ℂ × ℂ) :=
    {q | r.iterate r.h (H q) ∈ finiteChart.source ∧
      ‖r.finiteIterate r.h (H q) - H q‖ < b'}
  have hN : N ∈ 𝓝ˢ ({w} ×ˢ closedBall (0 : ℂ) 100) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨v,u⟩ ⟨hv,hu⟩
    have hvw : v = w := hv
    subst v
    have hz : H (w,u) ∈ ball w (r.radius w) := by
      rw [mem_ball, dist_eq_norm]
      dsimp [H]
      rw [add_sub_cancel_left, norm_mul]
      have hu' : ‖u‖ ≤ 100 := by simpa [mem_closedBall, dist_zero_right] using hu
      calc
        _ ≤ (α*r.radius w)*100 := mul_le_mul hratio.le hu' (norm_nonneg _) (by positivity)
        _ < _ := by nlinarith [mul_lt_mul_of_pos_right hsmall hr]
    obtain ⟨hfin, hF⟩ := prefixOnRadius r w hr r.h le_rfl
    have hdc : ContinuousAt (fun q : ℂ × ℂ => r.displacement q.1) (w,u) :=
      (show ContinuousAt r.displacement (w,u).1 from ha.continuousAt).comp (continuous_fst.continuousAt (x := (w,u)))
    have hc : ContinuousAt H (w,u) :=
      continuous_fst.continuousAt.add (hdc.mul continuous_snd.continuousAt)
    have hf : ContinuousAt (fun q => ‖r.finiteIterate r.h (H q) - H q‖) (w,u) :=
      (((hF.1.2 _ hz).continuousAt.comp hc).sub hc).norm
    filter_upwards [hc.eventually (isOpen_ball.mem_nhds hz),
      hf.eventually (gt_mem_nhds ((hlong u hu).2.trans_lt hbb'))] with q hq hq'
    exact ⟨hfin hq, hq'⟩
  rw [isCompact_singleton.nhdsSet_prod_eq (isCompact_closedBall (0 : ℂ) 100),
    Filter.mem_prod_iff] at hN
  obtain ⟨V, hV, W, hW, hVN⟩ := hN
  have hVw : V ∈ 𝓝 w := mem_nhdsSet_iff_forall.mp hV w (mem_singleton w)
  filter_upwards [hp, hn, hrat, hj, hbne, hVw] with z hz hzd hzr hzder hzb hzV
  refine ⟨(prefixOnRadius r z hz r.k r.times.2.le).1 (mem_ball_self hz), hzd, hzr,
    (analyticDisplacement r z hz).differentiableAt, hzder, b', hzb, ?_⟩
  intro u hu
  have huW := subset_of_mem_nhdsSet hW hu
  exact ⟨(hVN (show (z,u) ∈ V ×ˢ W from ⟨hzV, huW⟩)).1,
    (hVN (show (z,u) ∈ V ×ˢ W from ⟨hzV, huW⟩)).2.le⟩

open D13Unified Specs.YeChenII.FlowExist

private def fieldOn (U : Set ℂ) (v : ℂ → ℂ) (hU : IsOpen U)
    (hv : ContDiffOn ℝ 1 v U) : Field :=
  ⟨U, hU, fun z => v z, hv.continuousOn.domRestrict⟩

private theorem fieldOn_eval {U : Set ℂ} {v : ℂ → ℂ} {hU : IsOpen U}
    {hv : ContDiffOn ℝ 1 v U} {z : ℂ} (hz : z ∈ U) :
    velocity (fieldOn U v hU hv) z = v z := by
  unfold velocity Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue
  exact dite_eq_left hz

private theorem fieldOn_c1 {U : Set ℂ} {v : ℂ → ℂ} {hU : IsOpen U}
    (hv : ContDiffOn ℝ 1 v U) : C1 (fieldOn U v hU hv) :=
  hv.congr fun _ hz => fieldOn_eval hz

private theorem velocitySmooth (r : CylinderReturn) (U : Set ℂ) (hU : IsOpen U)
    (hr : ∀ w ∈ U, 0 < r.radius w) :
    ContDiffOn ℝ 1 (fun w => Complex.I * r.displacement w) U := by
  have h : DifferentiableOn ℂ (fun w => Complex.I * r.displacement w) U := fun w hw =>
    ((analyticDisplacement r w (hr w hw)).differentiableAt.const_mul _).differentiableWithinAt
  exact (h.contDiffOn hU).restrict_scalars ℝ

private def stopField (r : CylinderReturn) (α τ : ℝ) (hα : 0 < α) (ha : α < 1/200) : Field :=
  fieldOn {w | CylinderStopTests r α τ w} (fun w => Complex.I * r.displacement w)
    (stopOpen r α τ hα ha) (velocitySmooth r _ (stopOpen r α τ hα ha) fun _ hw =>
      pos_of_mul_pos_right ((norm_nonneg _).trans_lt hw.2.2.1) hα.le)

private theorem stopField_c1 (r : CylinderReturn) (α τ : ℝ)
    (hα : 0 < α) (ha : α < 1/200) : C1 (stopField r α τ hα ha) :=
  fieldOn_c1 _

private theorem stopField_eval (r : CylinderReturn) (α τ : ℝ)
    (hα : 0 < α) (ha : α < 1/200) {z : ℂ} (hz : CylinderStopTests r α τ z) :
    velocity (stopField r α τ hα ha) z = Complex.I * r.displacement z :=
  fieldOn_eval (U := {w | CylinderStopTests r α τ w}) hz

private theorem trajectoryOfDeriv (X : Field) (I : OpenTimeInterval) (u : ℝ → ℂ)
    (hdom : MapsTo u I.carrier X.domain)
    (hder : ∀ t ∈ I.carrier, HasDerivAt u (velocity X (u t)) t) : Trajectory X I u := by
  refine ⟨?_, hdom, hder⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen I.isOpen]
  refine ⟨fun t ht => (hder t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  have hcont : ContinuousOn u I.carrier := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn (velocity X) X.domain := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact X.continuous_field.congr fun z => by
      change X.field z = velocity X z
      unfold velocity Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue
      rw [dite_eq_left z.property]
  exact (hv.comp hcont hdom).congr fun t ht => (hder t ht).deriv


open private real_deriv_log_norm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private theorem logDisplacementBound (r : CylinderReturn) (α : ℝ)
    (J : OpenTimeInterval) (w : ℝ → ℂ) (h0 : 0 ∈ J.carrier)
    (hstop : ∀ t ∈ J.carrier, r.displacement (w t) ≠ 0 ∧
      DifferentiableAt ℂ r.displacement (w t) ∧ ‖deriv r.displacement (w t)‖ ≤ α)
    (hw : ∀ t ∈ J.carrier, HasDerivAt w (Complex.I * r.displacement (w t)) t)
    (t : ℝ) (ht : t ∈ J.carrier) :
    |Real.log ‖r.displacement (w t)‖ - Real.log ‖r.displacement (w 0)‖| ≤ α * |t| := by
  let q := r.displacement ∘ w
  have hq (s : ℝ) (hs : s ∈ J.carrier) :
      HasDerivAt q (deriv r.displacement (w s) * (Complex.I * q s)) s := by
    exact ((hstop s hs).2.1.hasDerivAt.complexToReal_fderiv).comp_hasDerivAt s (hw s hs)
  have hl (s : ℝ) (hs : s ∈ J.carrier) :
      HasDerivAt (fun s => Real.log ‖q s‖)
        ((deriv r.displacement (w s)) * Complex.I).re s := by
    have h := real_deriv_log_norm (hq s hs) (hstop s hs).1
    have hne : q s ≠ 0 := (hstop s hs).1
    rwa [← mul_assoc, mul_div_cancel_right₀ _ hne] at h
  have hbound (s : ℝ) (hs : s ∈ J.carrier) :
      ‖((deriv r.displacement (w s)) * Complex.I).re‖ ≤ α := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one]
    exact (hstop s hs).2.2
  have hh := (convex_iff_ordConnected.mpr J.ordConnected : Convex ℝ J.carrier)
  simpa only [q, Function.comp_apply, Real.norm_eq_abs, sub_zero] using
    hh.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hl s hs).hasDerivWithinAt) hbound h0 ht

/-- A bounded derivative on the portion of the interval near a finite end
gives a limit in the complete state space. -/
private theorem tendstoAtFiniteEnd {w : ℝ → ℂ} {e : ℝ} {J : OpenTimeInterval}
    [NeBot (𝓝[J.carrier] e)] (M : ℝ) (hM : 0 < M)
    (hw : ∀ t ∈ J.carrier ∩ ball e 1, ∃ v : ℂ, HasDerivAt w v t ∧ ‖v‖ ≤ M) :
    ∃ z, Tendsto w (𝓝[J.carrier] e) (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  let δ := min 1 (ε / (4*M))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  let A := J.carrier ∩ ball e δ
  have hA : A ∈ 𝓝[J.carrier] e := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds e hδ))
  refine ⟨w '' A, image_mem_map hA, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hsub : A ⊆ J.carrier ∩ ball e 1 :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  let v : ℝ → ℂ := fun x => deriv w x
  have hder (x : ℝ) (hx : x ∈ A) : HasDerivWithinAt w (v x) A x ∧ ‖v x‖ ≤ M := by
    obtain ⟨a, ha, hna⟩ := hw x (hsub hx)
    dsimp [v]
    rw [ha.deriv]
    exact ⟨ha.hasDerivWithinAt, hna⟩
  have hconv : Convex ℝ A :=
    (convex_iff_ordConnected.mpr J.ordConnected).inter (convex_ball e δ)
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).1) (fun x hx => (hder x hx).2) ht hs
  rw [← dist_eq_norm, ← dist_eq_norm] at h
  refine h.trans_lt ?_
  have hh := dist_triangle_right s t e
  have hsδ : dist s e < ε / (4*M) := (mem_ball.mp hs.2).trans_le (min_le_right _ _)
  have htδ : dist t e < ε / (4*M) := (mem_ball.mp ht.2).trans_le (min_le_right _ _)
  have heq : ε / (4*M) + ε / (4*M) = ε / (2*M) := by field_simp; norm_num
  have hst : dist s t < ε / (2*M) := by linarith
  have hmul := mul_lt_mul_of_pos_left hst hM
  calc
    _ < M * (ε / (2*M)) := hmul
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

private theorem upperEndClosure {J : OpenTimeInterval} {a : EReal} {e : ℝ}
    (hJ : J.carrier = {t : ℝ | a < (t : EReal) ∧ t < e}) (h0 : 0 ∈ J.carrier) :
    e ∈ closure J.carrier := by
  have h0' : a < ((0 : ℝ) : EReal) ∧ (0 : ℝ) < e := by simpa only [hJ, mem_ofPred_eq] using h0
  have hsub : Ioo 0 e ⊆ J.carrier := by
    intro x hx
    rw [hJ]
    exact ⟨h0'.1.trans (EReal.coe_lt_coe_iff.mpr hx.1), hx.2⟩
  apply closure_mono hsub
  rw [closure_Ioo h0'.2.ne]
  exact ⟨h0'.2.le, le_rfl⟩

private theorem lowerEndClosure {J : OpenTimeInterval} {e : ℝ} {b : EReal}
    (hJ : J.carrier = {t : ℝ | e < t ∧ (t : EReal) < b}) (h0 : 0 ∈ J.carrier) :
    e ∈ closure J.carrier := by
  have h0' : e < (0 : ℝ) ∧ ((0 : ℝ) : EReal) < b := by simpa only [hJ, mem_ofPred_eq] using h0
  have hsub : Ioo e 0 ⊆ J.carrier := by
    intro x hx
    rw [hJ]
    exact ⟨hx.1, (EReal.coe_lt_coe_iff.mpr hx.2).trans h0'.2⟩
  apply closure_mono hsub
  rw [closure_Ioo h0'.1.ne]
  exact ⟨le_rfl, h0'.1.le⟩


private theorem stopLimit (r : CylinderReturn) (α τ : ℝ) (hα : 0 < α) (ha : α < 1/200)
    (J : OpenTimeInterval) (w : ℝ → ℂ) (h0 : 0 ∈ J.carrier)
    (hstop : ∀ t ∈ J.carrier, CylinderStopTests r α τ (w t))
    (hw : ∀ t ∈ J.carrier, HasDerivAt w (Complex.I * r.displacement (w t)) t)
    (e : ℝ) [NeBot (𝓝[J.carrier] e)] :
    ∃ z, Tendsto w (𝓝[J.carrier] e) (𝓝 z) ∧ r.displacement z ≠ 0 ∧
      0 < r.radius z ∧ ‖r.displacement z‖ ≤ α * r.radius z ∧
      ‖deriv r.displacement z‖ ≤ α ∧ CylinderStopLongReturnBound r τ z := by
  let q := fun t => r.displacement (w t)
  let A := α * (|e| + 1)
  let M := Real.exp (Real.log ‖q 0‖ + A)
  let m := Real.exp (Real.log ‖q 0‖ - A)
  have hb (t : ℝ) (ht : t ∈ J.carrier ∩ ball e 1) : m ≤ ‖q t‖ ∧ ‖q t‖ ≤ M := by
    have h := logDisplacementBound r α J w h0 (fun s hs => by
      obtain ⟨_, hd, _, hdiff, hder, _⟩ := hstop s hs
      exact ⟨hd, hdiff, hder.le⟩) hw t ht.1
    change |Real.log ‖q t‖ - Real.log ‖q 0‖| ≤ α * |t| at h
    have ht' : |t - e| < 1 := by simpa [Real.dist_eq] using (mem_ball.mp ht.2)
    have hte : |t| ≤ |e| + 1 := by
      have := abs_add_le (t-e) e
      rw [sub_add_cancel] at this
      linarith
    have h' := abs_le.mp (h.trans (mul_le_mul_of_nonneg_left hte hα.le))
    have hexp := Real.exp_log (norm_pos_iff.mpr (hstop t ht.1).2.1)
    constructor
    · show Real.exp _ ≤ ‖r.displacement (w t)‖
      rw [← hexp]
      exact Real.exp_le_exp.mpr (by dsimp [A]; linarith [h'.1])
    · show ‖r.displacement (w t)‖ ≤ Real.exp _
      rw [← hexp]
      exact Real.exp_le_exp.mpr (by dsimp [A]; linarith [h'.2])
  obtain ⟨z, hz⟩ := tendstoAtFiniteEnd M (Real.exp_pos _) (fun t ht =>
    ⟨_, hw t ht.1, by simpa only [norm_mul, Complex.norm_I, one_mul] using (hb t ht).2⟩)
  have hnear : ∀ᶠ t in 𝓝[J.carrier] e, t ∈ J.carrier ∩ ball e 1 :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds e zero_lt_one))
  have hrad : Tendsto (fun t => α * r.radius (w t)) (𝓝[J.carrier] e)
      (𝓝 (α * r.radius z)) :=
    tendsto_const_nhds.mul ((radiusContinuous r).continuousAt.tendsto.comp hz)
  have hma : m ≤ α * r.radius z := ge_of_tendsto hrad (hnear.mono fun t ht =>
    (hb t ht).1.trans (hstop t ht.1).2.2.1.le)
  have hrz : 0 < r.radius z := pos_of_mul_pos_right ((Real.exp_pos _).trans_le hma) hα.le
  have haz := analyticDisplacement r z hrz
  have hqz : Tendsto q (𝓝[J.carrier] e) (𝓝 (r.displacement z)) :=
    haz.continuousAt.tendsto.comp hz
  have hmz : m ≤ ‖r.displacement z‖ := ge_of_tendsto hqz.norm
    (hnear.mono fun t ht => (hb t ht).1)
  have hdz : r.displacement z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hmz)
  have hratio := le_of_tendsto_of_tendsto hqz.norm hrad
    (hnear.mono fun t ht => (hstop t ht.1).2.2.1.le)
  have hder : ‖deriv r.displacement z‖ ≤ α :=
    le_of_tendsto (haz.deriv.continuousAt.norm.tendsto.comp hz)
      (hnear.mono fun t ht => (hstop t ht.1).2.2.2.2.1.le)
  refine ⟨z, hz, hdz, hrz, hratio, hder, ?_⟩
  intro u hu
  let y := z + r.displacement z * u
  have hu' : ‖u‖ ≤ 100 := by simpa [mem_closedBall, dist_zero_right] using hu
  have hy : y ∈ ball z (r.radius z) := by
    rw [mem_ball, dist_eq_norm]
    dsimp [y]
    rw [add_sub_cancel_left, norm_mul]
    calc
      _ ≤ (α * r.radius z) * 100 :=
        mul_le_mul hratio hu' (norm_nonneg _) (by positivity)
      _ < _ := by nlinarith [mul_lt_mul_of_pos_right ha hrz]
  obtain ⟨hfin, hF⟩ := prefixOnRadius r z hrz r.h le_rfl
  refine ⟨hfin hy, ?_⟩
  have hy' : Tendsto (fun t => w t + q t * u) (𝓝[J.carrier] e) (𝓝 y) :=
    hz.add (hqz.mul tendsto_const_nhds)
  have hval := ((((hF.1.2 _ hy).continuousAt.tendsto).comp hy').sub hy').norm
  exact le_of_tendsto_of_tendsto hval (tendsto_const_nhds.mul hqz.norm)
    (hnear.mono fun t ht => by
      obtain ⟨b, hb, hb'⟩ := (hstop t ht.1).2.2.2.2.2
      exact (hb' u hu).2.trans hb.le)


private theorem saturatedOnBoundary (r : CylinderReturn) (α τ : ℝ)
    (hα : 0 < α) (ha : α < 1/200) (z : ℂ)
    (hd : r.displacement z ≠ 0) (hr : 0 < r.radius z)
    (hratio : ‖r.displacement z‖ ≤ α * r.radius z)
    (hder : ‖deriv r.displacement z‖ ≤ α) (hlong : CylinderStopLongReturnBound r τ z)
    (hn : ¬ CylinderStopTests r α τ z) :
    ‖r.displacement z‖ = α * r.radius z ∨ ‖deriv r.displacement z‖ = α ∨
      ∃ u ∈ closedBall (0 : ℂ) 100,
        ‖r.finiteIterate r.h (z + r.displacement z * u) -
          (z + r.displacement z * u)‖ = τ * ‖r.displacement z‖ := by
  rcases hratio.lt_or_eq with hratio | heq
  · rcases hder.lt_or_eq with hder | heq
    · right; right
      let f := fun u : ℂ =>
        ‖r.finiteIterate r.h (z + r.displacement z * u) - (z + r.displacement z * u)‖
      have hm : MapsTo (fun u => z + r.displacement z * u)
          (closedBall (0 : ℂ) 100) (ball z (r.radius z)) := by
        intro u hu
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
        have hu' : ‖u‖ ≤ 100 := by simpa [mem_closedBall, dist_zero_right] using hu
        calc
          _ ≤ (α * r.radius z) * 100 :=
            mul_le_mul hratio.le hu' (norm_nonneg _) (by positivity)
          _ < _ := by nlinarith [mul_lt_mul_of_pos_right ha hr]
      have hf := (prefixOnRadius r z hr r.h le_rfl).2.1
      have hc : ContinuousOn f (closedBall 0 100) :=
        ((hf.2 |> fun h => show ContinuousOn (r.finiteIterate r.h) (ball z (r.radius z))
            from fun x hx => (h x hx).continuousAt.continuousWithinAt).comp
            (by fun_prop) hm |>.sub (by fun_prop)).norm
      obtain ⟨u, hu, hmax⟩ := (isCompact_closedBall (0 : ℂ) 100).exists_isMaxOn
        ⟨0, mem_closedBall_self (by norm_num)⟩ hc
      refine ⟨u, hu, ((hlong u hu).2).antisymm ?_⟩
      apply le_of_not_gt
      intro hb
      apply hn
      exact ⟨(prefixOnRadius r z hr r.k r.times.2.le).1 (mem_ball_self hr),
        hd, hratio, (analyticDisplacement r z hr).differentiableAt, hder,
        f u, hb, fun v hv => ⟨(hlong v hv).1, hmax hv⟩⟩
    · exact Or.inr (Or.inl heq)
  · exact Or.inl heq

private def Dominates (r : CylinderReturn) (α τ : ℝ) (T : CylinderTrajectory) : Prop :=
  ∀ (J : OpenTimeInterval) (v : ℝ → ℂ), 0 ∈ J.carrier → v 0 = r.p →
    (∀ t ∈ J.carrier, CylinderStopTests r α τ (v t)) →
    (∀ t ∈ J.carrier, HasDerivAt v (Complex.I * r.displacement (v t)) t) →
    J.carrier ⊆ T.time.interior ∧ EqOn T.w v J.carrier

private theorem maximalStop (r : CylinderReturn) (α τ : ℝ)
    (hα : 0 < α) (ha : α < 1/200) (hp : CylinderStopTests r α τ r.p) :
    ∃ T : CylinderTrajectory, StoppedCylinderCurve r α τ T ∧
      CylinderStopEndpoints r α τ T ∧ Dominates r α τ T := by
  classical
  let X := stopField r α τ hα ha
  have hX : C1 X := stopField_c1 _ _ _ _ _
  let J := timeInterval X r.p
  let w := fun t => flow X t r.p
  obtain ⟨hsol, h0, hw0, hmax⟩ := YeChenII.FlowExist.maximalTrajectory X hX r.p hp
  obtain ⟨a, b, ha0, hb0, hJ⟩ :=
    D13Unified.Ch04.MaximalSolution.open_interval_endpoints J 0 h0
  let I : CylinderInterval := ⟨a,b⟩
  have hI : J.carrier = I.interior := hJ
  let W := fun t => if t ∈ J.carrier then w t else limUnder (𝓝[J.carrier] t) w
  let T : CylinderTrajectory := ⟨I,W⟩
  have hW : EqOn W w J.carrier := fun t ht => ite_eq_left ht
  have hstop (t : ℝ) (ht : t ∈ J.carrier) : CylinderStopTests r α τ (w t) :=
    hsol.2.1 t ht
  have hder (t : ℝ) (ht : t ∈ J.carrier) :
      HasDerivAt w (Complex.I * r.displacement (w t)) t := by
    have h := hsol.2.2 t ht
    change HasDerivAt w (velocity (stopField r α τ hα ha) (w t)) t at h
    rw [stopField_eval r α τ hα ha (hstop t ht)] at h
    exact h
  have hWT (t : ℝ) (ht : t ∈ T.time.interior) :
      HasDerivAt T.w (Complex.I * T.d r t) t := by
    have ht' : t ∈ J.carrier := hI ▸ ht
    rw [CylinderTrajectory.d, show T.w t = w t from hW ht']
    have hnear : ∀ᶠ s in 𝓝 t, s ∈ J.carrier := J.isOpen.mem_nhds ht'
    exact (hder t ht').congr_of_eventuallyEq (hnear.mono fun s hs => hW hs)
  have hST (t : ℝ) (ht : t ∈ T.time.interior) : CylinderStopTests r α τ (T.w t) := by
    rw [show T.w t = w t from hW (hI ▸ ht)]
    exact hstop t (hI ▸ ht)
  have hdom : Dominates r α τ T := by
    intro L v hL0 hv0 hLv hv
    have hvTr : Trajectory X L v := trajectoryOfDeriv X L v hLv (fun t ht => by
      change HasDerivAt v (velocity (stopField r α τ hα ha) (v t)) t
      rw [stopField_eval r α τ hα ha (hLv t ht)]
      exact hv t ht)
    obtain ⟨hsub, heq⟩ := hmax L v hvTr hL0 hv0
    exact ⟨hI ▸ hsub, fun t ht => (hW (hsub ht)).trans (heq ht)⟩
  refine ⟨T, ⟨⟨hI ▸ h0, (hW h0).trans hw0, fun t ht => ⟨(hST t ht).1, hWT t ht⟩⟩,
    hST, ?_⟩, ?_, hdom⟩
  · intro U hU hUs _ _
    have hopen : IsOpen U.time.interior :=
      (isOpen_lt continuous_const continuous_coe_real_ereal).inter
        (isOpen_lt continuous_coe_real_ereal continuous_const)
    have hord : OrdConnected U.time.interior := by
      constructor
      intro x hx y hy t ht
      exact ⟨hx.1.trans_le (EReal.coe_le_coe_iff.mpr ht.1),
        (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hy.2⟩
    let JU : OpenTimeInterval := ⟨⟨U.time.interior, ⟨0,hU.1⟩, hord⟩, hopen⟩
    exact (hdom JU U.w hU.1 hU.2.1 hUs (fun t ht => (hU.2.2 t ht).2)).1
  · intro s e he
    have heJ : e ∉ J.carrier := by
      rw [hJ]
      cases s
      · change a = (e : EReal) at he
        simp [he]
      · change b = (e : EReal) at he
        simp [he]
    have hcl : e ∈ closure J.carrier := by
      cases s
      · change a = (e : EReal) at he
        apply lowerEndClosure (b := b) _ h0
        simpa only [he, EReal.coe_lt_coe_iff] using hJ
      · change b = (e : EReal) at he
        apply upperEndClosure (a := a) _ h0
        simpa only [he, EReal.coe_lt_coe_iff] using hJ
    let _ : NeBot (𝓝[J.carrier] e) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    obtain ⟨z, hz, hd, hr, hrat, hd', hlong⟩ :=
      stopLimit r α τ hα ha J w h0 hstop hder e
    have hTe : T.w e = z := (ite_eq_right heJ).trans hz.limUnder_eq
    have hlim : Tendsto T.w (𝓝[T.time.interior] e) (𝓝 z) := by
      rw [← hI]
      have hnear : ∀ᶠ t in 𝓝[J.carrier] e, t ∈ J.carrier := self_mem_nhdsWithin
      exact hz.congr' (hnear.mono fun t ht => (hW ht).symm)
    have hn : ¬ CylinderStopTests r α τ z := by
      intro hzstop
      have hzX : z ∈ X.domain := hzstop
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp X.isOpen_domain z hzX
      let K := closedBall z (δ/2)
      have hK : K ⊆ X.domain := (closedBall_subset_ball (by linarith)).trans hball
      have hevent : ∀ᶠ t in 𝓝[J.carrier] e, w t ∈ K :=
        hz (mem_of_superset (ball_mem_nhds _ (by positivity : 0 < δ/2))
          ball_subset_closedBall)
      obtain ⟨η, hη, hmaps⟩ := Metric.mem_nhdsWithin_iff.mp hevent
      cases s
      · change a = (e : EReal) at he
        have hJe : J.carrier = {t : ℝ | e < t ∧ (t : EReal) < b} := by
          simpa only [he, EReal.coe_lt_coe_iff] using hJ
        have htail : ∃ c > e, MapsTo w (J.carrier ∩ Iic c) K := by
          refine ⟨e+η/2, by linarith, fun t ht => hmaps ?_⟩
          have hh := ht.1
          rw [hJe] at hh
          have ht' : e < t := hh.1
          have ht'' : t ≤ e + η/2 := ht.2
          exact ⟨by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht')]
                    linarith, ht.1⟩
        obtain ⟨ε, hε, L, v, hL, hv, hev⟩ := YeChenII.FlowExist.leftContinuation
          X hX J w e b hsol hJe K (isCompact_closedBall _ _) hK htail
        have hsub : J.carrier ⊆ L.carrier := by
          rw [hJe, hL]
          exact fun t ht => ⟨by linarith [ht.1], ht.2⟩
        have hen : e ∈ L.carrier := by
          rw [hL]
          exact ⟨by linarith, he ▸ ha0.trans hb0⟩
        exact heJ ((hmax L v hv (hsub h0) ((hev h0).trans hw0)).1 hen)
      · change b = (e : EReal) at he
        have hJe : J.carrier = {t : ℝ | a < (t : EReal) ∧ t < e} := by
          simpa only [he, EReal.coe_lt_coe_iff] using hJ
        have htail : ∃ c < e, MapsTo w (J.carrier ∩ Ici c) K := by
          refine ⟨e-η/2, by linarith, fun t ht => hmaps ?_⟩
          have hh := ht.1
          rw [hJe] at hh
          have ht' : t < e := hh.2
          have ht'' : e - η/2 ≤ t := ht.2
          exact ⟨by rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht')]
                    linarith, ht.1⟩
        obtain ⟨ε, hε, L, v, hL, hv, hev⟩ := YeChenII.FlowExist.rightContinuation
          X hX J w a e hsol hJe K (isCompact_closedBall _ _) hK htail
        have hsub : J.carrier ⊆ L.carrier := by
          rw [hJe, hL]
          exact fun t ht => ⟨ht.1, by linarith [ht.2]⟩
        have hen : e ∈ L.carrier := by
          rw [hL]
          exact ⟨he ▸ ha0.trans hb0, by linarith⟩
        exact heJ ((hmax L v hv (hsub h0) ((hev h0).trans hw0)).1 hen)
    dsimp only
    rw [CylinderTrajectory.d, hTe]
    exact ⟨hlim, (prefixOnRadius r z hr r.k r.times.2.le).1 (mem_ball_self hr),
      hd, hr, hrat, (analyticDisplacement r z hr).differentiableAt, hd', hlong,
      saturatedOnBoundary r α τ hα ha z hd hr hrat hd' hlong hn⟩

open RtTwoSpec (returnStep normalizedReturn normalizedReturnDomain)
open private iterate_holomorphic finite_iterate_holomorphic radius_eq_sSup
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius

private def initialScale (r : CylinderReturn) : ℂ :=
  returnStep r.affineMap.map.val r.k r.p

private theorem scale_eq_displacement (r : CylinderReturn)
    (h : r.iterate r.k r.p ∈ finiteChart.source) :
    initialScale r = r.displacement r.p := by
  change OnePoint.elim (r.iterate r.k r.p) 0 (fun z => z - r.p) =
    finiteChart (r.iterate r.k r.p) - r.p
  generalize r.iterate r.k r.p = q at h ⊢
  cases q using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

private def zoom (r : CylinderReturn) (u : ℂ) : ℂ := r.p + initialScale r * u

private def zoomIterate (r : CylinderReturn) (a : ℕ) : ℂ → ℂ :=
  normalizedReturn r.affineMap.map.val a r.p (initialScale r)

private theorem holomorphicFinite (r : CylinderReturn) (a : ℕ) (z : ℂ)
    (hz : r.iterate a z ∈ finiteChart.source) : DifferentiableAt ℂ (r.finiteIterate a) z := by
  let F := RatdefsSpec.ratIterate r.affineMap.map a
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x =>
    (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ F).mp
      (iterate_holomorphic r.affineMap.map a)).2 x (mem_univ x)).1
  let U := (F ∘ DiskSpec.sphereFinite) ⁻¹' finiteChart.source
  have hU : IsOpen U := D12Complex.finiteChart_homeomorph.1.preimage
    (hF.comp D12Complex.continuous_sphereFinite)
  exact (finite_iterate_holomorphic r.affineMap.map a hU (mapsTo_preimage _ _)).2 z hz

private theorem zoomDerivative (r : CylinderReturn) (a : ℕ) (u : ℂ)
    (hd : initialScale r ≠ 0) (hu : r.iterate a (zoom r u) ∈ finiteChart.source) :
    HasDerivAt (zoomIterate r a) (deriv (r.finiteIterate a) (zoom r u)) u := by
  have hs : HasDerivAt (zoom r) (initialScale r) u := by
    have h := (hasDerivAt_const u r.p).add ((hasDerivAt_id u).const_mul (initialScale r))
    rw [mul_one, zero_add] at h
    exact h
  have h := ((((holomorphicFinite r a _ hu).hasDerivAt).comp u hs).sub_const r.p).div_const
    (initialScale r)
  rwa [mul_div_cancel_right₀ _ hd] at h

private theorem zoomDerivativeBound (r : CylinderReturn) (a : ℕ) (c : ℂ) (R E : ℝ)
    (hd : initialScale r ≠ 0) (_hR : 0 ≤ R)
    (hfin : ∀ u ∈ closedBall (0 : ℂ) (R+1),
      r.iterate a (zoom r u) ∈ finiteChart.source)
    (hval : ∀ u ∈ closedBall (0 : ℂ) (R+1), ‖zoomIterate r a u - (u+c)‖ ≤ E) :
    ∀ u ∈ closedBall (0 : ℂ) R, ‖deriv (r.finiteIterate a) (zoom r u) - 1‖ ≤ 2*E := by
  intro u hu
  let q := fun v => zoomIterate r a v - (v+c)
  have hball : ball u 1 ⊆ closedBall (0 : ℂ) (R+1) := by
    intro v hv
    exact mem_closedBall.mpr ((dist_triangle v u 0).trans
      (by linarith [mem_ball.mp hv, mem_closedBall.mp hu]))
  have hq (v : ℂ) (hv : v ∈ closedBall 0 (R+1)) :
      HasDerivAt q (deriv (r.finiteIterate a) (zoom r v)-1) v :=
    (zoomDerivative r a v hd (hfin v hv)).sub ((hasDerivAt_id v).add_const c)
  have hqu := hq u (hball (mem_ball_self zero_lt_one))
  rw [← hqu.deriv]
  have hm : MapsTo q (ball u 1) (closedBall (q u) (2*E)) := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm]
    have h := norm_sub_le (q v) (q u)
    linarith [hval v (hball hv), hval u (hball (mem_ball_self zero_lt_one))]
  simpa only [div_one] using Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun v hv => (hq v (hball hv)).differentiableAt.differentiableWithinAt) hm zero_lt_one

private theorem enlargedRadius (r : CylinderReturn) (u : ℂ) (R : ℝ)
    (hR : 0 < R) (hd : initialScale r ≠ 0)
    (hf : ∀ v ∈ closedBall (0 : ℂ) (‖u‖+R), r.iterate r.h (zoom r v) ∈ finiteChart.source)
    (hb : ∀ v ∈ closedBall (0 : ℂ) (‖u‖+R),
      ‖deriv (r.finiteIterate r.h) (zoom r v) - 1‖ ≤ 1/2) :
    ‖initialScale r‖ * R ≤ r.radius (zoom r u) := by
  let S := ball (zoom r u) (‖initialScale r‖ * R)
  let inv := fun z : ℂ => (z - r.p) / initialScale r
  have hInv (z : ℂ) : zoom r (inv z) = z := by
    dsimp [zoom, inv]
    field_simp
    ring
  have hs (z : ℂ) (hz : z ∈ S) : inv z ∈ closedBall (0 : ℂ) (‖u‖+R) := by
    have hz' : ‖z - zoom r u‖ < ‖initialScale r‖ * R := by
      rw [← dist_eq_norm]
      exact mem_ball.mp hz
    have him : ‖inv z - u‖ ≤ R := by
      rw [show inv z - u = (z - zoom r u) / initialScale r by
        dsimp [inv, zoom]; field_simp; ring, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hd)).mpr (by nlinarith)
    rw [mem_closedBall, dist_zero_right]
    have h := norm_sub_le (inv z - u) (-u)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
    linarith
  have hfin (z : ℂ) (hz : z ∈ S) : r.iterate r.h z ∈ finiteChart.source :=
    hInv z ▸ hf (inv z) (hs z hz)
  have hdiff (z : ℂ) (hz : z ∈ S) := holomorphicFinite r r.h z (hfin z hz)
  have hder (z : ℂ) (hz : z ∈ S) :
      HasDerivAt (fun x => r.finiteIterate r.h x - x) (deriv (r.finiteIterate r.h) z - 1) z :=
    (hdiff z hz).hasDerivAt.sub (hasDerivAt_id z)
  have hinj : InjOn (r.finiteIterate r.h) S := by
    intro x hx y hy heq
    have hbound (z : ℂ) (hz : z ∈ S) : ‖deriv (r.finiteIterate r.h) z - 1‖ ≤ 1/2 :=
      hInv z ▸ hb (inv z) (hs z hz)
    have h := (convex_ball (zoom r u) (‖initialScale r‖ * R)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hder z hz).hasDerivWithinAt) hbound hy hx
    rw [heq, show r.finiteIterate r.h y - x - (r.finiteIterate r.h y - y) = -(x-y) by ring,
      norm_neg] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  have hadm : ‖initialScale r‖ * R ∈
      RtRadiusDefSpec.iterateUnivalenceRadii r.affineMap.map r.h (zoom r u) :=
    ⟨mul_pos (norm_pos_iff.mpr hd) hR, hfin, ⟨isOpen_ball, hdiff⟩, hinj⟩
  have heq := radius_eq_sSup r.affineMap.map r.h r.affineMap.degree_ge_two
    r.affineMap.infinity_critical (Nat.succ_le_of_lt (lt_trans r.times.1 r.times.2)) (zoom r u)
  change r.radius (zoom r u) = _ at heq
  rw [heq]
  exact le_csSup (iterateUnivalenceRadii_bddAbove r.affineMap.map r.h
    r.affineMap.degree_ge_two (Nat.succ_le_of_lt (lt_trans r.times.1 r.times.2)) (zoom r u)) hadm


private theorem zoomDisplacement (r : CylinderReturn) (u : ℂ) (hd : initialScale r ≠ 0) :
    r.displacement (zoom r u) / initialScale r - 1 = zoomIterate r r.k u - (u+1) := by
  change (r.finiteIterate r.k (zoom r u) - zoom r u) / initialScale r - 1 =
    (r.finiteIterate r.k (zoom r u) - r.p) / initialScale r - (u+1)
  dsimp [zoom]
  field_simp
  ring

private theorem eventualStops {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (τ : ι → ℝ) (hin : TwoReturnInput l r) (hslow : SlowLongReturn l r τ)
    (α : ℝ) (ha : 0 < α) (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ i in l, initialScale (r i) ≠ 0 ∧ initialScale (r i) = (r i).displacement (r i).p ∧
      ∀ u ∈ closedBall (0 : ℂ) B, CylinderStopTests (r i) α (τ i) (zoom (r i) u) ∧
        ‖(r i).displacement (zoom (r i) u) / initialScale (r i) - 1‖ < ε := by
  let R := 2 / α + 1
  let L := B + R + 201
  let κ := min ε (min (α/4) (1/4))
  have hR : 0 < R := by dsimp [R]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hκ : 0 < κ := lt_min hε (lt_min (by positivity) (by norm_num))
  have hκε : κ ≤ ε := min_le_left ..
  have hκα : κ ≤ α/4 := (min_le_right ..).trans (min_le_left ..)
  have hκ₄ : κ ≤ 1/4 := (min_le_right ..).trans (min_le_right ..)
  have hf := hin.1.1 (closedBall (0 : ℂ) L) (isCompact_closedBall _ _) (subset_univ _)
  have hg := hin.2.1 (closedBall (0 : ℂ) L) (isCompact_closedBall _ _) (subset_univ _)
  have hfclose := hin.1.2 (closedBall (0 : ℂ) L) (isCompact_closedBall _ _)
    (subset_univ _) (1/4) (by norm_num)
  have hgclose := hin.2.2 (closedBall (0 : ℂ) L) (isCompact_closedBall _ _)
    (subset_univ _) κ hκ
  have hflong := hslow.2.2 L (1/4) (by norm_num)
  filter_upwards [hf,hg,hfclose,hgclose,hflong,hslow.2.1] with i hfi hgi hfc hgc hfl hτ
  let s := r i
  let d := initialScale s
  have h0 : (0 : ℂ) ∈ closedBall 0 L := mem_closedBall_self hL.le
  have hd : d ≠ 0 := (hgi h0).1
  have hG0 : s.iterate s.k s.p ∈ finiteChart.source := by
    have h := (hgi h0).2
    change s.iterate s.k (s.p + d * 0) ∈ finiteChart.source at h
    simpa only [mul_zero, add_zero] using h
  refine ⟨hd, scale_eq_displacement s hG0, ?_⟩
  have hfs (v : ℂ) (hv : v ∈ closedBall 0 L) : s.iterate s.h (zoom s v) ∈ finiteChart.source :=
    (hfi hv).2
  have hgs (v : ℂ) (hv : v ∈ closedBall 0 L) : s.iterate s.k (zoom s v) ∈ finiteChart.source :=
    (hgi hv).2
  have hF (v : ℂ) (hv : v ∈ closedBall 0 L) : ‖zoomIterate s s.h v - (v+0)‖ ≤ 1/4 := by
    simpa only [dist_eq_norm, id_eq, add_zero, zoomIterate, initialScale, s] using (hfc v hv).le
  have hG (v : ℂ) (hv : v ∈ closedBall 0 L) : ‖zoomIterate s s.k v - (v+1)‖ < κ := by
    simpa only [dist_eq_norm, zoomIterate, initialScale, s] using hgc v hv
  have hFder := zoomDerivativeBound s s.h 0 (B+R) (1/4) hd (by positivity)
    (fun v hv => hfs v (closedBall_subset_closedBall (by dsimp [L]; linarith) hv))
    (fun v hv => hF v (closedBall_subset_closedBall (by dsimp [L]; linarith) hv))
  have hGder := zoomDerivativeBound s s.k 1 B κ hd hB
    (fun v hv => hgs v (closedBall_subset_closedBall (by dsimp [L]; linarith) hv))
    (fun v hv => (hG v (closedBall_subset_closedBall (by dsimp [L]; linarith) hv)).le)
  intro u hu
  have huB : ‖u‖ ≤ B := by simpa [mem_closedBall, dist_zero_right] using hu
  have huL : u ∈ closedBall 0 L := closedBall_subset_closedBall (by dsimp [L]; linarith) hu
  let w := zoom s u
  let q := s.displacement w / d
  have hq : ‖q-1‖ < κ := by rw [zoomDisplacement s u hd]; exact hG u huL
  have hq1 : 1/2 ≤ ‖q‖ := by
    have h := norm_sub_le (1-q) (-q : ℂ)
    rw [sub_neg_eq_add, sub_add_cancel, norm_one, norm_neg, norm_sub_rev] at h
    linarith
  have hq2 : ‖q‖ ≤ 2 := by
    have h := norm_sub_le (q-1) (-1 : ℂ)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at h
    linarith
  have hqmul : q*d = s.displacement w := div_mul_cancel₀ _ hd
  have hn : ‖s.displacement w‖ = ‖q‖ * ‖d‖ := by rw [← hqmul, norm_mul]
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hlongR : ‖d‖ * R ≤ s.radius w := enlargedRadius s u R hR hd
    (fun v hv => hfs v (closedBall_subset_closedBall (by dsimp [L]; linarith) hv))
    (fun v hv => by
      have h := hFder v (closedBall_subset_closedBall (by linarith) hv)
      linarith)
  have haR : 2 < α * R := by
    dsimp [R]
    rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one]
    linarith
  have hshort : HasDerivAt s.displacement (deriv (s.finiteIterate s.k) w - 1) w :=
    (holomorphicFinite s s.k w (hgs u huL)).hasDerivAt.sub (hasDerivAt_id w)
  refine ⟨⟨hgs u huL, norm_pos_iff.mp (by rw [hn]; positivity), ?_,
    hshort.differentiableAt, ?_, ?_⟩, hq.trans_le hκε⟩
  · calc
      ‖s.displacement w‖ ≤ 2*‖d‖ := by rw [hn]; exact mul_le_mul_of_nonneg_right hq2 hdpos.le
      _ < (α*R)*‖d‖ := mul_lt_mul_of_pos_right haR hdpos
      _ = α*(‖d‖*R) := by ring
      _ ≤ α*s.radius w := mul_le_mul_of_nonneg_left hlongR ha.le
  · rw [hshort.deriv]
    exact (hGder u hu).trans_lt (by linarith)
  · refine ⟨‖d‖ * (1/4 * τ i), ?_, ?_⟩
    · rw [hn]
      calc
        _ < ‖d‖ * (1/2 * τ i) := by gcongr; norm_num
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right hq1 (mul_nonneg hdpos.le hτ.le)
          nlinarith
    · intro v hv
      have hv' : ‖v‖ ≤ 100 := by simpa [mem_closedBall, dist_zero_right] using hv
      have huv : u + q*v ∈ closedBall 0 L := by
        rw [mem_closedBall, dist_zero_right]
        have hh := mul_le_mul hq2 hv' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
        have hadd := norm_add_le u (q*v)
        rw [norm_mul] at hadd
        dsimp [L]
        linarith
      have heq : zoom s (u+q*v) = w+s.displacement w*v := by
        change s.p + d * (u+q*v) = (s.p+d*u) + s.displacement w*v
        rw [← hqmul]
        ring
      refine ⟨heq ▸ hfs _ huv, ?_⟩
      rw [← heq]
      have hrew : ((s.finiteIterate s.h (zoom s (u+q*v)) - zoom s (u+q*v)) / d) =
          zoomIterate s s.h (u+q*v) - (u+q*v) := by
        change _ = (s.finiteIterate s.h (zoom s (u+q*v)) - s.p)/d - (u+q*v)
        rw [show zoom s (u+q*v) = s.p+d*(u+q*v) from rfl]
        field_simp
        ring
      have h := hfl (u+q*v) huv
      change ‖zoomIterate s s.h (u+q*v) - (u+q*v)‖ ≤ 1/4 * τ i at h
      rw [← hrew, norm_div, div_le_iff₀ hdpos, mul_comm (1/4 * τ i) ‖d‖] at h
      exact h


private def zoomField (r : CylinderReturn) (α τ : ℝ) (ha : 0 < α) (ha' : α < 1/200) : Field := by
  let U := {w | CylinderStopTests r α τ w}
  let V := zoom r ⁻¹' U
  have hU := stopOpen r α τ ha ha'
  have hz : ContDiff ℝ 1 (zoom r) := by unfold zoom; fun_prop
  have hv : ContDiffOn ℝ 1 (fun u =>
      (Complex.I * r.displacement (zoom r u)) / initialScale r) V :=
    ((velocitySmooth r U hU (fun z hz =>
      pos_of_mul_pos_right ((norm_nonneg _).trans_lt hz.2.2.1) ha.le)).comp
      hz.contDiffOn (mapsTo_preimage _ _)).div_const _
  exact fieldOn V _ (hU.preimage hz.continuous) hv

private theorem zoomField_c1 (r : CylinderReturn) (α τ : ℝ) (ha : 0 < α) (ha' : α < 1/200) :
    C1 (zoomField r α τ ha ha') := fieldOn_c1 _

private theorem zoomField_eval (r : CylinderReturn) (α τ : ℝ) (ha : 0 < α) (ha' : α < 1/200)
    {u : ℂ} (hu : CylinderStopTests r α τ (zoom r u)) :
    velocity (zoomField r α τ ha ha') u =
      Complex.I * r.displacement (zoom r u) / initialScale r :=
  fieldOn_eval (U := zoom r ⁻¹' {w | CylinderStopTests r α τ w}) hu

private def referenceField : Field :=
  fieldOn univ (fun _ => Complex.I) isOpen_univ contDiffOn_const

private theorem referenceField_eval (u : ℂ) : velocity referenceField u = Complex.I :=
  fieldOn_eval (U := univ) (hU := isOpen_univ) (hv := contDiffOn_const) (mem_univ u)

private def referencePath (t : ℝ) : ℂ := Complex.I * (t : ℂ)

private theorem referencePath_deriv (t : ℝ) : HasDerivAt referencePath Complex.I t := by
  convert Complex.ofRealCLM.hasDerivAt.const_smul Complex.I (x := t) using 1
  · rfl
  · simp

private theorem referenceFlow :
    (timeInterval referenceField 0).carrier = univ ∧
      ∀ t, flow referenceField t 0 = referencePath t := by
  let J : OpenTimeInterval := ⟨⟨univ, ⟨0, mem_univ _⟩, ordConnected_univ⟩, isOpen_univ⟩
  have htraj : Trajectory referenceField J referencePath := trajectoryOfDeriv referenceField J
    referencePath (mapsTo_univ _ _) (fun t _ => by
      rw [referenceField_eval]
      exact referencePath_deriv t)
  obtain ⟨hsub, heq⟩ := (YeChenII.FlowExist.maximalTrajectory referenceField
    (fieldOn_c1 contDiffOn_const) (0 : ℂ) (mem_univ _)).2.2.2
      J referencePath htraj (mem_univ _) (by simp [referencePath])
  exact ⟨univ_subset_iff.mp hsub, fun t => heq (mem_univ t)⟩

private theorem trackingOnCompact {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (τ : ι → ℝ) (hin : TwoReturnInput l r) (hs : SlowLongReturn l r τ)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1/200) (T : ι → CylinderTrajectory)
    (hT : ∀ᶠ i in l, Dominates (r i) α (τ i) (T i))
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ i in l, Icc (-B) B ⊆ (T i).time.interior ∧
      ∀ t ∈ Icc (-B) B,
        ‖((T i).w t - (r i).p) / (r i).displacement (r i).p - Complex.I*(t : ℂ)‖ < ε ∧
        ‖(T i).d (r i) t / (r i).displacement (r i).p - 1‖ < ε := by
  let X := referenceField
  have hX : C1 X := fieldOn_c1 contDiffOn_const
  have h0 : (0 : ℝ) ∈ Icc (-B) B := ⟨by linarith, hB.le⟩
  obtain ⟨ρ, L, hρ, hL, _, _, hstability⟩ :=
    YeChenII.FlowExist.compactTimeStability X hX 0 (mem_univ _) (-B) B h0
      (by rw [show (timeInterval X 0).carrier = univ from referenceFlow.1]; exact subset_univ _)
  let E := Real.exp (L * (B - -B))
  let m := min (ρ/4) (ε/2)
  let δ := min ε (m / (1 + E * (B - -B)))
  have hE : 0 < E := Real.exp_pos _
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have h2B : 0 < B - -B := by linarith
  have hden : 0 < 1 + E * (B - -B) := by positivity
  have hδ : 0 < δ := lt_min hε (div_pos hm hden)
  have hδsmall : E * ((B - -B) * δ) < m := by
    have h := (le_div_iff₀ hden).mp
      (min_le_right ε (m / (1 + E * (B - -B))))
    change δ * (1 + E*(B - -B)) ≤ m at h
    nlinarith
  have htime (t : ℝ) (ht : t ∈ Icc (-B) B) : |t| ≤ B := abs_le.mpr ht
  have href (t : ℝ) : flow X t 0 = referencePath t := referenceFlow.2 t
  have hrefnorm (t : ℝ) : ‖referencePath t‖ = |t| := by
    simp [referencePath, Real.norm_eq_abs]
  have htube (q : ℝ × ℂ) (hq : q ∈ closedTube (fun t => flow X t 0) (-B) B ρ) :
      q.2 ∈ closedBall (0 : ℂ) (B+ρ) := by
    change q.1 ∈ Icc (-B) B ∧ ‖q.2 - flow X q.1 0‖ ≤ ρ at hq
    rw [href] at hq
    have h := norm_sub_le (q.2 - referencePath q.1) (-referencePath q.1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hrefnorm] at h
    rw [mem_closedBall, dist_zero_right]
    linarith [htime _ hq.1, hq.2]
  filter_upwards [eventualStops l r τ hin hs α ha (B+ρ) δ (by positivity) hδ, hT]
    with i ⟨hd, hd0, hst⟩ hdom
  let s := r i
  let Y := zoomField s α (τ i) ha ha'
  have hYs : C1 Y := zoomField_c1 _ _ _ _ _
  have hY0 : (0 : ℂ) ∈ Y.domain := (hst 0 (mem_closedBall_self (by positivity))).1
  have hY : closedTube (fun t => flow X t 0) (-B) B ρ ⊆ (dynamics Y).domain :=
    fun q hq => (hst q.2 (htube q hq)).1
  have herr (q : ℝ × ℂ) (hq : q ∈ closedTube (fun t => flow X t 0) (-B) B ρ) :
      ‖velocity Y q.2 - velocity X q.2‖ ≤ δ := by
    obtain ⟨hstop, hclose⟩ := hst q.2 (htube q hq)
    change ‖velocity (zoomField s α (τ i) ha ha') q.2 - velocity referenceField q.2‖ ≤ δ
    rw [zoomField_eval s α (τ i) ha ha' hstop, referenceField_eval, mul_div_assoc,
      ← mul_sub_one, norm_mul, Complex.norm_I, one_mul]
    exact hclose.le
  have hsmall : Real.exp (L * (B - -B)) * (‖(0 : ℂ) - 0‖ + (B - -B)*δ) < ρ / 2 := by
    simp only [sub_self, norm_zero, zero_add]
    exact hδsmall.trans_le ((min_le_left _ _).trans (by linarith))
  obtain ⟨hsub, _, hclose⟩ := hstability Y hYs hY δ hδ.le herr 0 hsmall
  let J := timeInterval Y 0
  let y := fun t => flow Y t 0
  obtain ⟨hy, hy0, hyval, _⟩ := YeChenII.FlowExist.maximalTrajectory Y hYs 0 hY0
  let v := zoom s ∘ y
  have hv0 : v 0 = s.p := by
    change zoom s (flow Y 0 0) = s.p
    rw [show flow Y 0 0 = 0 from hyval]
    simp [zoom]
  have hvStop (t : ℝ) (ht : t ∈ J.carrier) : CylinderStopTests s α (τ i) (v t) :=
    hy.2.1 t ht
  have hvDer (t : ℝ) (ht : t ∈ J.carrier) :
      HasDerivAt v (Complex.I * s.displacement (v t)) t := by
    have h := hy.2.2 t ht
    change HasDerivAt y (velocity (zoomField s α (τ i) ha ha') (y t)) t at h
    rw [zoomField_eval s α (τ i) ha ha' (hvStop t ht)] at h
    have h' := (h.const_mul (initialScale s)).const_add s.p
    convert h' using 1
    · rfl
    · rw [mul_comm (initialScale s), div_mul_cancel₀ _ hd]
      rfl
  obtain ⟨hTI, hTeq⟩ := hdom J v hy0 hv0 hvStop hvDer
  refine ⟨hsub.trans hTI, ?_⟩
  intro t ht
  have htJ := hsub ht
  have hte := hTeq htJ
  have happrox : ‖y t - referencePath t‖ < m := by
    have hh := (hclose t ht).1
    simp only [href, sub_self, norm_zero, zero_add] at hh
    have ht2 : |t| ≤ B - -B := (htime t ht).trans (by linarith)
    have hp : Real.exp (L * |t|) * (|t| * δ) ≤ E * ((B - -B) * δ) :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht2 hL))
        (mul_le_mul_of_nonneg_right ht2 hδ.le) (by positivity) hE.le
    exact (hh.trans hp).trans_lt hδsmall
  have hyt : y t ∈ closedBall (0 : ℂ) (B+ρ) :=
    htube (t,y t) ⟨ht, by
      change ‖y t - flow X t 0‖ ≤ ρ
      rw [href]
      exact happrox.le.trans (le_trans (min_le_left _ _) (by linarith))⟩
  have hnormed : (v t - s.p) / initialScale s = y t := by
    change (s.p + initialScale s * y t - s.p) / initialScale s = y t
    rw [add_sub_cancel_left, mul_comm (initialScale s), mul_div_cancel_right₀ _ hd]
  constructor
  · change ‖((T i).w t - s.p) / s.displacement s.p - referencePath t‖ < ε
    rw [hte, ← hd0, hnormed]
    exact happrox.trans_le ((min_le_right _ _).trans (by linarith))
  · rw [CylinderTrajectory.d, hte, ← hd0]
    exact (hst (y t) hyt).2.trans_le (min_le_left _ _)

theorem stoppedTrack : StoppedTrack := by
  classical
  refine ⟨1/200, by norm_num, ?_⟩
  intro ι l r τ hin hs α ha ha'
  have hinit : ∀ᶠ i in l, CylinderStopTests (r i) α (τ i) (r i).p :=
    (eventualStops l r τ hin hs α ha 0 1 le_rfl zero_lt_one).mono fun i hi => by
      simpa only [zoom, mul_zero, add_zero] using (hi.2.2 0 (mem_closedBall_self le_rfl)).1
  have chooseT (i : ι) (hi : CylinderStopTests (r i) α (τ i) (r i).p) :
      ∃ T : CylinderTrajectory, StoppedCylinderCurve (r i) α (τ i) T ∧
        CylinderStopEndpoints (r i) α (τ i) T ∧ Dominates (r i) α (τ i) T :=
    maximalStop (r i) α (τ i) ha ha' hi
  let T := fun i => if h : CylinderStopTests (r i) α (τ i) (r i).p then
    (chooseT i h).choose else ⟨⟨⊥, ⊤⟩, fun _ => (r i).p⟩
  have hT : ∀ᶠ i in l, StoppedCylinderCurve (r i) α (τ i) (T i) ∧
      CylinderStopEndpoints (r i) α (τ i) (T i) ∧ Dominates (r i) α (τ i) (T i) :=
    hinit.mono fun i hi => by simpa only [T, dite_eq_left hi] using (chooseT i hi).choose_spec
  have hconv := trackingOnCompact l r τ hin hs α ha ha' T (hT.mono fun _ h => h.2.2)
  exact ⟨T, hT.mono (fun _ h => ⟨h.1,h.2.1⟩),
    fun B hB => (hconv B 1 hB zero_lt_one).mono (fun _ h => h.1),
    fun B hB ε hε => (hconv B ε hB hε).mono (fun _ h => h.2)⟩

end YeChenII.RtTrack
