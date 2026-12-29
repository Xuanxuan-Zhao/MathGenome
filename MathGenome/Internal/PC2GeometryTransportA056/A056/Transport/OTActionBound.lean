import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTActionBound
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSmoothHJ
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntegratedCE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTContinuityEquation
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Set Filter A056.Transport
open scoped BoundedContinuousFunction NNReal ENNReal Topology RealInnerProductSpace ContDiff
noncomputable section
namespace A056.OT.Dynamic
open private lowerBound integrableQ from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_02
open private slopeAbs from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_01
variable {n : ℕ} {a b s t : ℝ} {μ : Curve n a b} {K : Kernel ℝ (E n)} {v : Velocity n}

private lemma stripBound [IsMarkovKernel K] (h : AdmissibleVelocity μ K v)
    (hs : a ≤ s) (ht : t ≤ b) {u w : ℝ} (hu : s < u) (huw : u ≤ w) (hw : w < t)
    (F : ℝ × E n → ℝ) (hc : ContDiff ℝ ∞ F) {C : ℝ}
    (hb : ∀ p, |F p| ≤ C ∧ ‖fderiv ℝ F p‖ ≤ C)
    (hd : ∀ r ∈ Icc u w, ∀ x : E n, ∃ g : E n,
      (∀ y : E n, fderiv ℝ F (r,x) (0,y) = ⟪g,y⟫) ∧
        fderiv ℝ F (r,x) (1,0) + ‖g‖ ^ 2 / 2 ≤ 0) :
    (∫ x, F (w,x) ∂K w) - (∫ x, F (u,x) ∂K u) ≤
      (∫ r in s..t, (energy K v r).toReal) / 2 := by
  obtain ⟨hi,he⟩ := integratedCE h (hs.trans_lt hu) huw (hw.trans_le ht) F
    hc.continuous.continuousOn hc.contDiffOn
    ⟨C,fun z _ => by rw [Real.norm_eq_abs]; exact (hb z).1,fun z _ => (hb z).2⟩
  let M := Measure.compProd (volume.restrict (Ioo u w)) K
  have hv := h.2.1
  have hm : Integrable (fun z => ‖v z‖ ^ 2) M := by
    refine ⟨(hv.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm, M]
    rw [Measure.lintegral_compProd (hv.norm.pow_const 2).ennreal_ofReal]
    exact lt_of_le_of_lt (lintegral_mono_set (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (hs.trans hu.le) (hw.le.trans ht)))) h.2.2.1
  have mem : ∀ᵐ z ∂M, z.1 ∈ Ioo u w := by
    apply Measure.ae_compProd_of_ae_ae (measurable_fst measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact ae_of_all _ fun _ => hr
  rw [he]
  refine (MeasureTheory.integral_mono_ae hi (hm.div_const 2) ?_).trans ?_
  · filter_upwards [mem] with z hz
    obtain ⟨g,hg,hj⟩ := hd z.1 (Ioo_subset_Icc_self hz) z.2
    change fderiv ℝ F z (1,v z) ≤ ‖v z‖ ^ 2 / 2
    rw [show ((1,v z) : ℝ × E n) = (1,0) + (0,v z) by simp, map_add, hg]
    have hsq := norm_sub_sq_real g (v z)
    nlinarith [sq_nonneg ‖g - v z‖]
  rw [integral_div, Measure.integral_compProd hm]
  have eq (r : ℝ) : (∫ x, ‖v (r,x)‖ ^ 2 ∂K r) = (energy K v r).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (((hv.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable)
  simp_rw [eq]
  rw [intervalIntegral.integral_of_le (hu.le.trans (huw.trans hw.le)), restrict_Ioc_eq_restrict_Icc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact setIntegral_mono_set (IntegrableOn.mono_set (finiteEnergy K v hv h.2.2.1).2.2
    (Icc_subset_Icc hs ht)) (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      (Eventually.of_forall fun _ hx => ⟨hu.le.trans hx.1.le,hx.2.le.trans hw.le⟩)

private lemma compareIntegral {P : Measure (E n)} [IsProbabilityMeasure P]
    {f g : E n → ℝ} {c : ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ x, |f x - g x| ≤ c) :
    |(∫ x, f x ∂P) - ∫ x, g x ∂P| ≤ c := by
  rw [← MeasureTheory.integral_sub hf hg, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := P) (f := fun x => f x - g x)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

open private SmoothHJ.bounded from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSmoothHJ

private lemma qTrace [IsMarkovKernel K] (h : Represents μ K)
    (hs : a ≤ s) (ht : t ≤ b) (f : E n →ᵇ ℝ) {L : ℝ≥0} (hl : LipschitzWith L f)
    (hb : BddAbove (range ⇑f)) :
    ContinuousOn (fun r => ∫ x, hopfLax (r-s) f x ∂K r) (Icc s t) := by
  obtain ⟨B,hB⟩ := SmoothHJ.bounded (lowerBound f) hb
  have bd (r : ℝ) (x : E n) : ‖hopfLax (r-s) f x‖ ≤ B := by
    rw [Real.norm_eq_abs]; exact hB (r-s,x)
  have hc (r : ℝ) (hr : r ∈ Icc s t) :=
    (hopfLax_spatial (lowerBound f) hl (sub_nonneg.mpr hr.1)).continuous
  have hi (r w : ℝ) (hw : w ∈ Icc s t) : Integrable (hopfLax (w-s) f) (K r) :=
    (integrable_const B).mono' (hc w hw).aestronglyMeasurable (ae_of_all _ (bd w))
  intro u hu
  let q := BoundedContinuousFunction.mkOfBound ⟨hopfLax (u-s) f, hc u hu⟩ (B+B)
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (bd u x) (bd u y)))
  have hf : ContinuousOn (fun r => ∫ x, hopfLax (u-s) f x ∂K r) (Icc s t) := by
    apply ContinuousOn.mono (s := Icc a b) _ (Icc_subset_Icc hs ht)
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : (Icc a b).domRestrict (fun r => ∫ x, hopfLax (u-s) f x ∂K r) =
        fun r => ∫ x, q x ∂((μ r).law : Measure (E n)) := by
      funext r
      simp only [domRestrict_apply, h.2.2 r]
      rfl
    rw [eq]
    exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp h.1 q
  let C : ℝ := ↑(L ^ 2 / 2 : ℝ≥0)
  have lim : Tendsto (fun r => (∫ x, hopfLax (r-s) f x ∂K r) -
      ∫ x, hopfLax (u-s) f x ∂K r) (𝓝[Icc s t] u) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun r => C * dist (r-s) (u-s)) (𝓝[Icc s t] u) (𝓝 0) by
        simpa [ContinuousWithinAt] using (show Continuous (fun r : ℝ => C * dist (r-s) (u-s)) by
          fun_prop).continuousWithinAt (s := Icc s t) (x := u))
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Real.norm_eq_abs]
    apply compareIntegral (hi r r hr) (hi r u hu)
    intro x
    rw [← Real.dist_eq]
    exact (hopfLax_temporal (lowerBound f) hl x).dist_le_mul
      (r-s) (sub_nonneg.mpr hr.1) (u-s) (sub_nonneg.mpr hu.1)
  simpa only [sub_add_cancel, zero_add] using! lim.add (hf u hu)

theorem actionTest : Spec.actionTest := by
  intro n a b μ K v h S T hst f L hl
  haveI := h.1.2.1
  let s := S.val
  let t := T.val
  have st : s < t := hst
  have hb : BddAbove (range ⇑f) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (le_abs_self _).trans (f.norm_coe_le_norm x)
  let q := fun r => ∫ x, hopfLax (r-s) f x ∂K r
  let A := (∫ r in s..t, (energy K v r).toReal) / 2
  have cont : ContinuousOn q (Icc s t) := qTrace h.1 S.property.1 T.property.2 f hl hb
  have inner (u w : ℝ) (hu : s < u) (huw : u ≤ w) (hw : w < t) : q w - q u ≤ A := by
    obtain ⟨C,hC⟩ := hopfLax_smooth (lowerBound f) hb hl st u w hu huw hw
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨F,hF,hbF,hj⟩ := hC (ε/2) (by positivity)
    have H := stripBound h S.property.1 T.property.2 hu huw hw F hF hbF
      (fun r hr x => (hj r hr x).2)
    have err (r : ℝ) (hr : r ∈ Icc u w) :
        |(∫ x, F (r,x) ∂K r) - q r| ≤ ε/2 := by
      apply compareIntegral _ _ (fun x => (hj r hr x).1)
      · refine (integrable_const C).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs]; exact (hbF _).1
      · rw [h.1.2.2 (⟨r,⟨S.property.1.trans (hu.le.trans hr.1),
          hr.2.trans (hw.le.trans T.property.2)⟩⟩ : Icc a b)]
        exact integrableQ _ f hl (sub_pos.mpr (hu.trans_le hr.1))
    change _ ≤ A at H
    linarith [(abs_le.mp (err u (left_mem_Icc.mpr huw))).2,
      (abs_le.mp (err w (right_mem_Icc.mpr huw))).1]
  have right (u : ℝ) (hu : u ∈ Ioo s t) : q t - q u ≤ A := by
    apply le_on_closure (s := Ioo u t) (f := fun w => q w - q u) (g := fun _ => A)
      (fun w hw => inner u w hu.1 hw.1.le hw.2) _ continuousOn_const
    · rw [closure_Ioo hu.2.ne]; exact right_mem_Icc.mpr hu.2.le
    · rw [closure_Ioo hu.2.ne]
      exact (cont.mono (Icc_subset_Icc hu.1.le le_rfl)).sub continuousOn_const
  have H : q t - q s ≤ A :=
    le_on_closure (s := Ioo s t) (f := fun u => q t - q u) (g := fun _ => A)
      right (by rw [closure_Ioo st.ne]; exact continuousOn_const.sub cont)
      continuousOn_const (by rw [closure_Ioo st.ne]; exact left_mem_Icc.mpr st.le)
  simpa only [q, sub_self, hopfLax_zero] using H

theorem actionSquare : Spec.actionSquare := by
  intro n a b μ K v h s t hst
  rcases hst.eq_or_lt with rfl|hlt
  · simp [← show dist (μ s) (μ s) = Wp (μ s) (μ s) from rfl]
  have hp : 0 < t.val - s.val := sub_pos.mpr hlt
  have H : Wp (μ s) (μ t) ^ 2 / (2 * (t.val - s.val)) ≤
      (∫ r in s.val..t.val, (energy K v r).toReal) / 2 := by
    rw [quadraticDual _ _ hp]
    apply csSup_le
    · exact ⟨_,0,0,LipschitzWith.const _,rfl⟩
    rintro _ ⟨f,L,hl,rfl⟩
    have ht := actionTest h s t hlt f hl
    rwa [h.1.2.2 t, h.1.2.2 s] at ht
  linarith [(div_le_iff₀ (by positivity : 0 < 2 * (t.val - s.val))).mp H]

/-- A coarse integrable control gives existence of speed. Differentiating the
squared bound then sharpens this control without choosing partitions. -/
private lemma sharpControl {Z : Type} [MetricSpace Z] (u : ℝ → Z)
    {H : ℝ → ℝ} (hn : ∀ x, 0 ≤ H x) (hi : IntegrableOn H (Icc a b))
    (hsq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      dist (u s) (u t) ^ 2 ≤ (t-s) * ∫ r in s..t, H r) :
    IsACControl 2 u a b (fun r => Real.sqrt (H r)) := by
  have hi' : IntegrableOn H (Ioo a b) := hi.mono_set Ioo_subset_Icc_self
  have hl : MemLp (fun r => Real.sqrt (H r)) 2 (volume.restrict (Ioo a b)) := by
    rw [memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hi'.aestronglyMeasurable)]
    simp_rw [Real.sq_sqrt (hn _)]
    exact hi'
  refine ⟨hl,ae_of_all _ (fun _ => Real.sqrt_nonneg _),?_⟩
  intro s hs t ht hst
  have hab := hs.1.trans hs.2
  have gi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hi'
  have coarse : IsACControl 1 u a b (fun x => 1 + H x) := by
    refine ⟨memLp_one_iff_integrable.mpr ((integrable_const (1 : ℝ)).add hi'),
      ae_of_all _ (fun x => add_nonneg zero_le_one (hn x)),?_⟩
    intro x hx y hy hxy
    have ii : IntervalIntegrable H volume x y := gi.mono_set
      (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
    rw [intervalIntegral.integral_add intervalIntegrable_const ii,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have pos := intervalIntegral.integral_nonneg_of_ae (μ := volume) (f := H) hxy
      (ae_of_all _ hn)
    by_contra! bad
    have h₁ : y-x < dist (u x) (u y) := by linarith
    have h₂ : (∫ r in x..y, H r) < dist (u x) (u y) := by linarith
    nlinarith [hsq x hx y hy hxy, mul_pos (sub_pos.mpr bad) (lt_of_le_of_lt pos h₂), mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h₂.le)]
  obtain ⟨hd,ctrl,_⟩ := metricSpeed_minimal le_rfl coarse
  have bound : ∀ᵐ x ∂volume.restrict (Ioo a b),
      metricSpeed u (Icc a b) x ≤ Real.sqrt (H x) := by
    have deriv := ae_restrict_of_ae (s := Ioo a b) gi.ae_hasDerivAt_integral
    filter_upwards [hd,ctrl.2.1,deriv,ae_restrict_mem measurableSet_Ioo] with x hx hp dx hx'
    have mx := Ioo_subset_Icc_self hx'
    have ux : x ∈ uIcc a b := Icc_subset_uIcc mx
    have dl := slopeAbs (dx ux a left_mem_uIcc)
    rw [abs_of_nonneg (hn x)] at dl
    apply (Real.le_sqrt hp (hn x)).mpr
    apply le_of_tendsto_of_tendsto ((hx.2.mono_left (nhdsGT_le_nhdsNE 0)).pow 2)
      (dl.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hx'.2))] with d hd' hd''
    have dp : 0 < d := hd'
    have md : x+d ∈ Icc a b := ⟨by linarith [mx.1],by
      have : d < b-x := hd''
      linarith⟩
    have sqh := hsq x mx (x+d) md (by linarith)
    rw [add_sub_cancel_left, dist_comm] at sqh
    rw [intervalIntegral.integral_interval_sub_left
      (gi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc md)))
      (gi.mono_set (uIcc_subset_uIcc left_mem_uIcc ux)), abs_of_pos dp, div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr
    rw [sq d, ← mul_assoc, div_mul_cancel₀ _ dp.ne']
    exact sqh.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) dp.le)
  refine (ctrl.2.2 s hs t ht hst).trans ?_
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  rw [restrict_Ioo_eq_restrict_Icc] at bound hl
  have ci := ctrl.1.integrable le_rfl
  rw [restrict_Ioo_eq_restrict_Icc] at ci
  apply intervalIntegral.integral_mono_ae_restrict hst
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2
      (IntegrableOn.mono_set ci sub)
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2
      (IntegrableOn.mono_set (hl.integrable (by norm_num)) sub)
  · exact ae_restrict_of_ae_restrict_of_subset sub bound

private lemma actionControl (h : AdmissibleVelocity μ K v)
    [m : MetricSpace (Pp (E n) 2 one_le_two)] (hm : m.dist = Wp)
    (u : ℝ → Pp (E n) 2 one_le_two) (hu : ∀ r : Icc a b, u r = μ r) :
    IsACControl 2 u a b (fun r => Real.sqrt (energy K v r).toReal) := by
  haveI := h.1.2.1
  apply sharpControl u (fun _ => ENNReal.toReal_nonneg)
    (finiteEnergy K v h.2.1 h.2.2.1).2.2
  intro s hs t ht hst
  rw [show dist (u s) (u t) = Wp (u s) (u t) from congrFun (congrFun hm _) _,
    hu ⟨s,hs⟩,hu ⟨t,ht⟩]
  exact actionSquare h _ _ hst

theorem actionLength : Spec.actionLength := by
  intro n a b μ K v h s t hst
  classical
  let u := fun r => if hr : r ∈ Icc a b then μ ⟨r,hr⟩ else μ s
  have hu (r : Icc a b) : u r = μ r := by simp only [u,dif_pos r.property]
  have H := (actionControl h rfl u hu).2.2 s s.property t t.property hst
  rw [hu s,hu t] at H
  exact H

theorem actionSpeed : Spec.actionSpeed := by
  intro n a b μ K v h m hm u hu
  have ctrl := actionControl h hm u hu
  obtain ⟨hd,_,hb⟩ := metricSpeed_minimal (by norm_num) ctrl
  exact ⟨⟨_,ctrl⟩,hd.and hb⟩

end A056.OT.Dynamic
