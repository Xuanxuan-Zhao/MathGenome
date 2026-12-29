import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BorelExtension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BorelInversion
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Prod
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology Interval
namespace JointExpansions.AN15.Watson
open private deform dirNorm ptNorm decay good_of_gevrey Good from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.InverseContour
open private remainderInt remK terms Z from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BorelExtension

variable {W L R α β : ℝ} {g : ℂ → ℂ}

private def weight (W s : ℝ) := exp (-(W : ℂ) * s)
private def twist (g : ℂ → ℂ) (s : ℝ) (w : ℂ) := exp (s*w) * g w
private def quot (g : ℂ → ℂ) (W : ℝ) (w : ℂ) := g w / (W - w)
private def Lap (W : ℝ) (f : ℝ → ℂ) (z : ℂ) :=
  IntegrableOn (fun s => weight W s * f s) (Ioi 0) ∧
  (∫ s in Ioi 0, weight W s * f s) = z

/-- Fubini for one parametrized contour piece, with derivative q.
The product majorant is exp ((L-W)s) times the arc length density of |g|. -/
private lemma piece {S : Set ℝ} {p q : ℝ → ℂ} (hs : MeasurableSet S)
    (hw : L < W) (hp : Continuous p) (hq : Continuous q)
    (hr : ∀ t ∈ S, (p t).re ≤ L)
    (hc : ∀ t ∈ S, ContinuousAt g (p t))
    (hi : IntegrableOn (fun t => g (p t) * q t) S) :
    IntegrableOn (fun t => quot g W (p t) * q t) S ∧
    (∀ s : ℝ, 0 < s → IntegrableOn (fun t => twist g s (p t) * q t) S) ∧
    Lap W (fun s => ∫ t in S, twist g s (p t) * q t)
      (∫ t in S, quot g W (p t) * q t) := by
  let k := fun (s t : ℝ) => exp ((p t - W)*s) * (g (p t)*q t)
  have hcont : ContinuousOn (fun t => g (p t)*q t) S :=
    fun t ht => (((hc t ht).comp (hp.continuousAt)).mul hq.continuousAt).continuousWithinAt
  have hk : Integrable (Function.uncurry k)
      ((volume.restrict (Ioi 0)).prod (volume.restrict S)) := by
    have h := Integrable.mul_prod (integrableOn_exp_mul_Ioi (sub_neg.mpr hw) 0) (Integrable.norm hi)
    rw [Measure.prod_restrict] at h ⊢
    refine h.mono' (ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod hs)) ?_
    · exact (show Continuous (fun x : ℝ × ℝ => exp ((p x.2 - W)*x.1)) by
        fun_prop).continuousOn.mul (hcont.comp continuous_snd.continuousOn fun _ hx => hx.2)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod hs)] with x hx
      simp only [Function.uncurry, k, norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero, sub_re]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (sub_le_sub (hr _ hx.2) le_rfl) (le_of_lt hx.1))) (by positivity)
  have e (s t : ℝ) : k s t = weight W s * (twist g s (p t) * q t) := by
    simp only [k, weight, twist, show (p t - W)*s = -(W : ℂ)*s + s*p t by ring, exp_add, mul_assoc]
  have val : EqOn (fun t => ∫ s in Ioi (0 : ℝ), k s t)
      (fun t => quot g W (p t) * q t) S := by
    intro t ht
    have hn : (p t - W).re < 0 := by simpa using (hr t ht).trans_lt hw
    simp only [k, integral_mul_const, integral_exp_mul_complex_Ioi hn, ofReal_zero, mul_zero,
      exp_zero, quot, ← neg_sub (p t) (W : ℂ), inv_neg, div_eq_mul_inv]
    ring
  have left (s : ℝ) : (∫ t in S, k s t) = weight W s * ∫ t in S, twist g s (p t) * q t := by
    simp_rw [e, integral_const_mul]
  refine ⟨IntegrableOn.congr_fun hk.integral_prod_right val hs, ?_, ?_, ?_⟩
  · intro s h
    refine (Integrable.const_mul (Integrable.norm hi) (Real.exp (L*s))).mono'
      (((show Continuous (fun t => exp (s*p t)) by fun_prop).continuousOn.mul
        (fun t ht => ((hc t ht).comp hp.continuousAt).continuousWithinAt) |>.mul
          hq.continuousOn).aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    simp only [twist, norm_mul, norm_exp, re_ofReal_mul]
    rw [mul_assoc, mul_comm L]
    gcongr
    exact hr _ ht
  · exact hk.integral_prod_left.congr (Eventually.of_forall left)
  · simp_rw [← left]
    exact (integral_integral_swap (f := k) hk).trans (setIntegral_congr_fun hs val)

private def mass (α L : ℝ) (g : ℂ → ℂ) :=
  -(∫ t in Ioi L, rayForm (-α) g t) + (∫ t in Ioc (-α) α, arcForm L g t) +
    (∫ t in Ioi L, rayForm α g t)

private lemma assemble (hb : 0 < β) (hb' : β < π/2) (hl : 0 < L)
    (il : IntegrableOn (rayForm (-angle β) g) (Ioi L))
    (ia : IntegrableOn (arcForm L g) (Ioc (-angle β) (angle β)))
    (iu : IntegrableOn (rayForm (angle β) g) (Ioi L)) :
    HasWatsonIntegral β L g (mass (angle β) L g) := by
  have ha : -angle β ≤ angle β := neg_le_self (by unfold angle; positivity)
  refine ⟨hb,hb',hl,fun M hm => ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm).2
    (il.mono_set Ioc_subset_Ioi_self)).symm,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 ia,
    fun M hm => (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).2
      (iu.mono_set Ioc_subset_Ioi_self),-(∫ t in Ioi L, rayForm (-angle β) g t),_,?_,
    intervalIntegral_tendsto_integral_Ioi L iu tendsto_id,?_⟩
  · simpa only [intervalIntegral.integral_symm L, neg_neg, id_eq] using
      (intervalIntegral_tendsto_integral_Ioi L il tendsto_id).neg
  · rw [intervalIntegral.integral_of_le ha]; rfl

private lemma swap (hb : 0 < β) (hb' : β < π/2) (hl : 0 < L) (hw : L < W)
    (hc : ∀ t ≥ L, ∀ θ : ℝ, |θ| ≤ angle β → ContinuousAt g (point t θ))
    (hi : ∀ θ : ℝ, |θ| ≤ angle β → IntegrableOn (rayForm θ g) (Ioi L)) :
    HasWatsonIntegral β L (quot g W) (mass (angle β) L (quot g W)) ∧
    (∀ s : ℝ, 0 < s → HasWatsonIntegral β L (twist g s) (mass (angle β) L (twist g s))) ∧
    Lap W (fun s => mass (angle β) L (twist g s)) (mass (angle β) L (quot g W)) := by
  have ha : 0 ≤ angle β := by unfold angle; positivity
  have hθ (t) (ht : t ∈ Icc (-angle β) (angle β)) := abs_le.mpr ht
  have cp : Continuous (point L) := by unfold point direction; fun_prop
  have ia : IntegrableOn (arcForm L g) (Ioc (-angle β) (angle β)) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    exact (show ContinuousOn (fun t => g (point L t)) (Icc (-angle β) (angle β)) from
      fun t ht => ((hc L le_rfl t (hθ t ht)).comp cp.continuousAt).continuousWithinAt).mul
        (continuous_const.mul cp).continuousOn
  obtain ⟨qa,ta,la⟩ := piece (g := g) measurableSet_Ioc hw cp (continuous_const.mul cp)
    (fun t _ => (re_le_norm _).trans_eq (ptNorm hl t))
    (fun t ht => hc L le_rfl t (hθ t (Ioc_subset_Icc_self ht))) ia
  have de := decay (β := β) (s := 1) hb' ⟨1,trivial,one_pos,0,by simpa using hb,
    by simp [SectorSpec.polarPoint]⟩
  simp only [one_mul] at de
  have rayP (θ : ℝ) (ht : |θ| ≤ angle β) (hd : (direction θ).re < 0) :=
    piece (g := g) (p := fun t => point t θ) (q := fun _ => direction θ)
      measurableSet_Ioi hw (by unfold point; fun_prop) continuous_const
      (fun t h => by rw [point, re_ofReal_mul]; exact
        (mul_neg_of_pos_of_neg (hl.trans h) hd).le.trans hl.le)
      (fun t h => hc t (le_of_lt h) θ ht) (hi θ ht)
  obtain ⟨ql,tl,ll⟩ := rayP _ (by rw [abs_neg, abs_of_nonneg ha]) de.1
  obtain ⟨qu,tu,lu⟩ := rayP _ (by rw [abs_of_nonneg ha]) de.2
  refine ⟨assemble hb hb' hl ql qa qu, fun s h => assemble hb hb' hl (tl s h) (ta s h) (tu s h), ?_⟩
  unfold Lap mass
  simp only [mul_add, mul_neg]
  refine ⟨(ll.1.neg.add la.1).add lu.1, ?_⟩
  erw [integral_add (ll.1.neg.add la.1) lu.1, integral_add ll.1.neg la.1, integral_neg]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg ll.2) la.2) lu.2

open Monomial (liftPt exp_lift)

/- Remove the pole using the divided difference of w ↦ w g(w).
The discarded term is g(W) times the derivative of log w - log(W-w).
We lift log w along the contour and use the principal branch for log(W-w). -/
private def regular (g : ℂ → ℂ) (W : ℝ) (w : ℂ) :=
  -dslope (fun z => z * g z) (W : ℂ) w / w

private def prim (g : ℂ → ℂ) (W : ℝ) (z : ℂ) :=
  g W * (z - log (W - exp z))

private lemma primInt {a b : ℝ} {p v u : ℝ → ℂ}
    (hp : ∀ t ∈ [[a,b]], HasDerivAt p (v t / exp (p t)) t)
    (he : ∀ t ∈ [[a,b]], exp (p t) = u t)
    (hw : ∀ t ∈ [[a,b]], (u t).re < W)
    (iq : IntervalIntegrable (fun t => quot g W (u t) * v t) volume a b)
    (ir : IntervalIntegrable (fun t => regular g W (u t) * v t) volume a b) :
    (∫ t in a..b, quot g W (u t) * v t) - (∫ t in a..b, regular g W (u t) * v t) =
    prim g W (p b) - prim g W (p a) := by
  rw [← intervalIntegral.integral_sub iq ir]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => prim g W (p t)) _ (iq.sub ir)
  intro t ht
  have h := hp t ht
  have hs : (W : ℂ) - exp (p t) ∈ slitPlane :=
    Or.inl (by rw [he t ht, sub_re, ofReal_re]; exact sub_pos.mpr (hw t ht))
  have d := (h.sub ((h.cexp.const_sub (W : ℂ)).clog_real hs)).const_mul (g W)
  have hn : u t ≠ 0 := he t ht ▸ exp_ne_zero (p t)
  have hne : u t ≠ (W : ℂ) := fun e => (hw t ht).ne (by rw [e, ofReal_re])
  convert d using 1 <;> try rfl
  rw [he t ht, regular, dslope_of_ne _ hne, slope_def_field, quot]
  rw [← neg_sub (u t) (W : ℂ)]
  field_simp
  ring

private lemma primLimit {θ δ : ℝ} (hd : (direction θ).re < 0)
    (hδ : -π < δ) (hδ' : δ ≤ π) (he : direction δ = -direction θ) :
    Tendsto (fun r : ℝ => prim g W (liftPt r θ)) atTop
      (𝓝 (g W * (I * θ - I * δ))) := by
  have hs : -direction θ ∈ slitPlane := Or.inl (by rw [neg_re]; linarith)
  have h : Tendsto (fun r : ℝ => (W : ℂ) / r - direction θ) atTop (𝓝 (-direction θ)) := by
    simpa using ((tendsto_const_nhds (x := (W : ℂ))).mul
      (tendsto_ofReal_iff.mpr (tendsto_inv_atTop_zero (𝕜 := ℝ)))).sub_const (direction θ) |>.congr
        (f₂ := fun r : ℝ => (W : ℂ) / r - direction θ) (by simp [div_eq_mul_inv])
  have hl : log (-direction θ) = I * δ := by
    rw [← he, direction, log_exp] <;> simpa
  rw [← hl]
  refine ((tendsto_const_nhds (x := I * (θ : ℂ))).sub (h.clog hs) |>.const_mul (g W)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (isOpen_slitPlane.mem_nhds hs)] with r hr hn
  have hr' := ofReal_ne_zero.mpr hr.ne'
  rw [prim, exp_lift hr, show (W : ℂ) - point r θ = r * ((W : ℂ) / r - direction θ) by
    unfold point; field_simp, log_ofReal_mul hr (slitPlane_ne_zero hn), liftPt]
  ring

private lemma outer {C : ℝ} (hw : 0 < W) (ha : 0 ≤ α)
    (hb : ∀ t ≥ L, ∀ θ : ℝ, |θ| ≤ α → ‖g (point t θ)‖ * t ≤ C) :
    Tendsto (fun r : ℝ => ∫ t in (-α)..α, arcForm r (regular g W) t) atTop (𝓝 0) := by
  let D := C + ‖(W : ℂ) * g W‖
  have top : Tendsto (fun r : ℝ => r-W) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (b+W)).mono fun _ h => le_sub_iff_add_le.mpr h
  have h : Tendsto (fun r : ℝ => D / (r-W) * |α - -α|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := D)).div_atTop
      top).mul_const |α - -α|
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_gt_atTop W, eventually_ge_atTop L] with r hr hl
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le (neg_le_self ha)] at ht
  have hp := hw.trans hr
  have hn := ptNorm hp t
  have hd : r-W ≤ ‖point r t - W‖ := by
    simpa [hn, abs_of_pos hw] using norm_sub_norm_le (point r t) (W : ℂ)
  have ne := sub_ne_zero.mp (norm_pos_iff.mp ((sub_pos.mpr hr).trans_le hd))
  rw [arcForm, regular, norm_mul, norm_div, norm_neg, norm_mul, norm_I, one_mul, hn,
    div_mul_cancel₀ _ hp.ne', dslope_of_ne _ ne, slope_def_field, norm_div]
  have c : 0 ≤ C := le_trans (by positivity) (hb r hl t (abs_le.mpr ⟨ht.1.le,ht.2⟩))
  apply div_le_div₀ (by unfold D; positivity) _ (sub_pos.mpr hr) hd
  apply (norm_sub_le _ _).trans
  rw [norm_mul, hn, mul_comm r]
  exact add_le_add (hb _ hl _ (abs_le.mpr ⟨ht.1.le,ht.2⟩)) le_rfl

/-- Deforming the regular part to radius R leaves the endpoint change of
the primitive. The outer arc appears on the right with increasing angle. -/
private lemma finiteContour (hl : 0 < L) (hw : L < W) (hr : L ≤ R) (ha : 0 ≤ α)
    (hd : ∀ t ≥ L, ∀ θ : ℝ, |θ| ≤ α → DifferentiableAt ℂ (regular g W) (point t θ))
    (dn : (direction (-α)).re < 0) (dp : (direction α).re < 0)
    (il : IntervalIntegrable (rayForm (-α) (quot g W)) volume R L)
    (ia : IntervalIntegrable (arcForm L (quot g W)) volume (-α) α)
    (iu : IntervalIntegrable (rayForm α (quot g W)) volume L R) :
    (∫ t in R..L, rayForm (-α) (quot g W) t) +
    (∫ t in (-α)..α, arcForm L (quot g W) t) +
    (∫ t in L..R, rayForm α (quot g W) t) =
    (∫ t in (-α)..α, arcForm R (regular g W) t) +
      prim g W (liftPt R α) - prim g W (liftPt R (-α)) := by
  have rayEq (θ : ℝ) (ht : |θ| ≤ α) (hn : (direction θ).re < 0)
      (ii : IntervalIntegrable (rayForm θ (quot g W)) volume L R) :
      (∫ t in L..R, rayForm θ (quot g W) t) - (∫ t in L..R, rayForm θ (regular g W) t) =
        prim g W (liftPt R θ) - prim g W (liftPt L θ) := by
    have pos (t) (h : t ∈ [[L,R]]) : L ≤ t := (uIcc_of_le hr ▸ h : t ∈ Icc L R).1
    apply primInt (p := fun t => liftPt t θ) (u := fun t => point t θ)
      (v := fun _ => direction θ) _ (fun t h => exp_lift (hl.trans_le (pos t h)) θ) _ ii
    · apply ContinuousOn.intervalIntegrable
      exact fun t h => (((hd _ (pos t h) θ ht).continuousAt.comp (f := fun t => point t θ)
        (show Continuous (fun t => point t θ) by unfold point; fun_prop).continuousAt).mul
          continuousAt_const).continuousWithinAt
    · intro t h
      have hp := hl.trans_le (pos t h)
      rw [exp_lift hp, point, mul_comm (t : ℂ), div_mul_eq_div_div,
        div_self (show direction θ ≠ 0 from exp_ne_zero _), one_div]
      simpa [liftPt] using (Real.hasDerivAt_log hp.ne').ofReal_comp.add_const (I * θ)
    · intro t h
      rw [point, re_ofReal_mul]
      exact (mul_neg_of_pos_of_neg (hl.trans_le (pos t h)) hn).trans (hl.trans hw)
  have ar : (∫ t in (-α)..α, arcForm L (quot g W) t) -
      (∫ t in (-α)..α, arcForm L (regular g W) t) =
        prim g W (liftPt L α) - prim g W (liftPt L (-α)) := by
    apply primInt (p := liftPt L) (u := point L) (v := fun t => I * point L t)
      _ (fun t _ => exp_lift hl t) (fun t _ => (re_le_norm _).trans_lt ((ptNorm hl t).trans_lt hw)) ia
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [uIcc_of_le (neg_le_self ha)] at ht
      have cp : Continuous (point L) := by unfold point direction; fun_prop
      exact (((hd L le_rfl t (abs_le.mpr ht)).continuousAt.comp cp.continuousAt).mul
        (continuousAt_const.mul cp.continuousAt)).continuousWithinAt
    · intro t _
      rw [exp_lift hl, mul_div_cancel_right₀ _ (norm_pos_iff.mp ((ptNorm hl t).symm ▸ hl : 0 < ‖point L t‖))]
      simpa only [ofReal_one, mul_one] using! ((hasDerivAt_id' t).ofReal_comp.const_mul I).const_add (Real.log L : ℂ)
  rw [intervalIntegral.integral_symm L R]
  linear_combination -(rayEq _ (by rw [abs_neg, abs_of_nonneg ha]) dn il.symm) +
    (rayEq _ (abs_of_nonneg ha).le dp iu) + ar - (deform hl hr ha hd)

open private sectorOpen S from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BorelExtension

/-- The regular outer arc vanishes. At the upper and lower endpoints
the primitive tends respectively to πi g(W) and -πi g(W). -/
private lemma residue {C : ℝ} {z : ℂ}
    (hw : L < W) (hz : HasWatsonIntegral β L (quot g W) z)
    (dg : ∀ t ≥ L, ∀ θ : ℝ, |θ| ≤ angle β → DifferentiableAt ℂ g (point t θ))
    (bg : ∀ t ≥ L, ∀ θ : ℝ, |θ| ≤ angle β → ‖g (point t θ)‖ * t ≤ C) :
    z = Z * g W := by
  obtain ⟨hb,hb',hl,il,ia,iu,a,b,ta,tb,rfl⟩ := hz
  have wp := hl.trans hw
  have ha : 0 < angle β := by unfold angle; positivity
  have hap : angle β < π := by unfold angle; linarith
  let H := fun z : ℂ => z * g z
  have dH (t) (ht : L ≤ t) (θ) (hθ : |θ| ≤ angle β) :
      DifferentiableAt ℂ H (point t θ) := differentiableAt_id.mul (dg _ ht _ hθ)
  have d0 : DifferentiableAt ℂ (dslope H (W : ℂ)) (W : ℂ) := by
    have hn : S β ∩ {w : ℂ | L < ‖w‖} ∈ 𝓝 (W : ℂ) :=
      inter_mem ((sectorOpen hb').mem_nhds ⟨W,trivial,wp,0,by simpa using hb,
        by simp [polarPoint]⟩)
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa [abs_of_pos wp] using hw))
    apply DifferentiableOn.differentiableAt _ hn
    apply (differentiableOn_dslope hn).mpr
    rintro _ ⟨⟨r,_,hr,θ,hθ,rfl⟩,hm⟩
    change L < ‖point r θ‖ at hm
    rw [ptNorm hr] at hm
    change |θ - 0| < β at hθ
    rw [sub_zero] at hθ
    exact (dH r hm.le θ (by unfold angle; linarith [Real.pi_pos])).differentiableWithinAt
  have hd (t) (ht : L ≤ t) (θ) (hθ : |θ| ≤ angle β) :
      DifferentiableAt ℂ (regular g W) (point t θ) := by
    have d : DifferentiableAt ℂ (dslope H (W : ℂ)) (point t θ) := by
      by_cases e : point t θ = W
      · rwa [e]
      exact (differentiableAt_dslope_of_ne e).mpr (dH _ ht _ hθ)
    exact d.neg.div differentiableAt_id (norm_pos_iff.mp (by rw [ptNorm (hl.trans_le ht)]; exact hl.trans_le ht))
  have de := decay (β := β) (s := 1) hb' ⟨1,trivial,one_pos,0,by simpa using hb,
    by simp [SectorSpec.polarPoint]⟩
  simp only [one_mul] at de
  have tp := primLimit (g := g) (W := W) (δ := angle β - π) de.2
    (by linarith) (by linarith [Real.pi_pos]) (by
      rw [direction, ofReal_sub, mul_sub, exp_sub, mul_comm I (π : ℂ), exp_pi_mul_I, div_neg, div_one]; rfl)
  have tn := primLimit (g := g) (W := W) (δ := -angle β + π) de.1
    (by linarith [Real.pi_pos]) (by linarith) (by
      rw [direction, ofReal_add, mul_add, exp_add, mul_comm I (π : ℂ), exp_pi_mul_I, mul_neg_one]; rfl)
  have eq := (outer wp ha.le bg).add tp |>.sub tn
  have lim := (ta.add_const (∫ t in (-angle β)..angle β, arcForm L (quot g W) t)).add tb
  refine (tendsto_nhds_unique lim (eq.congr' ?_)).trans ?_
  · filter_upwards [eventually_ge_atTop L] with r hr
    exact (finiteContour hl hw hr ha.le hd de.1 de.2 (il r hr) ia (iu r hr)).symm
  · simp only [Z, ofReal_sub, ofReal_add, ofReal_neg]
    ring

private def rest (F : ℂ → ℂ) (a : ℕ → ℂ) (w : ℂ) := reciprocal F w - a 0 / w

private lemma restore {F B : ℂ → ℂ} {a : ℕ → ℂ} (hw : 0 < W)
    (h : Lap W (fun s => B s - a 0) (rest F a W)) :
    GevreySpec.DirectionalSumConverges B 0 (1 / (W : ℂ)) ∧
    GevreySpec.directionalSum B 0 (1 / (W : ℂ)) = F (1 / (W : ℂ)) := by
  have hn := ofReal_ne_zero.mpr hw.ne'
  have hk : GevreySpec.directionalKernel B 0 (1 / (W : ℂ)) =
      fun s : ℝ => weight W s * (B s - a 0) + weight W s * a 0 := by
    funext s
    simp [GevreySpec.directionalKernel, SectorSpec.polarPoint, weight, mul_comm (s : ℂ), mul_sub]
  have neg : (-(W : ℂ)).re < 0 := by simpa
  have hi := Integrable.mul_const (integrableOn_exp_mul_complex_Ioi neg 0) (a 0)
  unfold GevreySpec.DirectionalSumConverges GevreySpec.directionalSum
  rw [hk, integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi]
  refine ⟨⟨by simp [hn], h.1.add hi⟩, ?_⟩
  erw [integral_add h.1 hi, h.2, integral_mul_const, integral_exp_mul_complex_Ioi neg]
  simp [rest, reciprocal, InverseSpec.reciprocal]
  field_simp
  ring

private lemma identify {F B : ℂ → ℂ} {a : ℕ → ℂ} (hb : 0 < β) (hb' : β < π/2)
    (hB : ∀ s ∈ SectorSpec.openSector univ 0 β,
      HasIntegral β L (InverseSpec.kernel F s) (integral β L (InverseSpec.kernel F s)) ∧
      B s = InverseSpec.transform F β L s)
    (ht : ∀ s : ℝ, 0 < s → HasWatsonIntegral β L (twist (rest F a) s)
      (mass (angle β) L (twist (rest F a) s)))
    (hs : Lap W (fun s => mass (angle β) L (twist (rest F a) s)) (Z * rest F a W)) :
    Lap W (fun s => B s - a 0) (rest F a W) := by
  have nz : Z ≠ 0 := by simp [Z, Real.pi_ne_zero]
  have e : EqOn (fun s => Z⁻¹ * (weight W s * mass (angle β) L (twist (rest F a) s)))
      (fun s => weight W s * (B s - a 0)) (Ioi 0) := by
    intro s h
    have mem : (s : ℂ) ∈ SectorSpec.openSector univ 0 β :=
      ⟨s,trivial,h,0,by simpa using hb,by simp [SectorSpec.polarPoint]⟩
    obtain ⟨hi,he⟩ := hB s mem
    have m := remainderInt (a := a) hb' mem hi 1
    have k : remK F a s 1 = twist (rest F a) s := by
      funext w
      simp [remK, twist, rest, reciprocal, InverseSpec.reciprocal, sub_div, mul_div_assoc]
    rw [k] at m
    have mi := (ht s h).unique m
    simp only [Finset.sum_range_one, terms, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one] at mi
    dsimp only
    rw [mi, he, InverseSpec.transform]
    change Z⁻¹ * (_ * (_ - Z * a 0)) = _ * (Z⁻¹ * _ - a 0)
    field_simp
  refine ⟨IntegrableOn.congr_fun (hs.1.const_mul Z⁻¹) e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, hs.2, inv_mul_cancel_left₀ nz]

theorem borelInversion : InverseSpec.borelInversionType := by
  intro η r₀ β F B a _ he hr hf hg hb hβ hpatch
  obtain ⟨M,hm,hB⟩ := hpatch
  have ha : angle β < angle η := by unfold angle; linarith
  have h := hg (angle β) (by unfold angle; positivity) ha
  obtain ⟨N,C,_,hc⟩ := good_of_gevrey hr ha hf h
  obtain ⟨A,D,r,hA,hD,hp,ge⟩ := h
  obtain ⟨R,hR⟩ := exists_gt (max M (max N (1/r)))
  simp only [max_lt_iff] at hR
  refine ⟨R,hm.trans hR.1,?_⟩
  intro L hl W hw
  have hL := (hc.1.trans hR.2.1.le).trans hl
  have lp := zero_lt_one.trans_le hL
  have dg (t : ℝ) (ht : L ≤ t) (θ : ℝ) (hθ : |θ| ≤ angle β) :
      DifferentiableAt ℂ (rest F a) (point t θ) := by
    have dt := (hc.2.2 t (hR.2.1.le.trans (hl.trans ht)) θ hθ).1
    exact dt.sub ((differentiableAt_const _).div differentiableAt_id (norm_pos_iff.mp
      (by rw [ptNorm (lp.trans_le ht)]; exact lp.trans_le ht)))
  have bg (t : ℝ) (ht : L ≤ t) (θ : ℝ) (hθ : |θ| ≤ angle β) :
      ‖rest F a (point t θ)‖ * t ≤ C + ‖a 0‖ := by
    have tp := lp.trans_le ht
    apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) tp.le).trans
    rw [add_mul, norm_div (a 0), ptNorm tp, div_mul_cancel₀ _ tp.ne']
    exact add_le_add (hc.2.2 t (hR.2.1.le.trans (hl.trans ht)) θ hθ).2 le_rfl
  have rayI (θ : ℝ) (hθ : |θ| ≤ angle β) : IntegrableOn (rayForm θ (rest F a)) (Ioi L) := by
    have cc : ContinuousOn (rayForm θ (rest F a)) (Ioi L) := by
      intro t ht
      exact (((dg t (le_of_lt ht) θ hθ).continuousAt.comp (f := fun u => point u θ)
        (by unfold point; fun_prop)).mul continuousAt_const).continuousWithinAt
    refine (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) lp)
      (A*D)).mono' (cc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have tl : L < t := ht
    have tp := lp.trans tl
    have inv {u : ℝ} (hu : 0 < u) (hu' : 1/u < R) : 1/t < u :=
      (div_lt_iff₀ tp).2 (by rw [mul_comm]; exact (div_lt_iff₀ hu).1 ((hu'.trans_le hl).trans tl))
    have hn : ‖1 / point t θ‖ = 1/t := by rw [norm_div, norm_one, ptNorm tp]
    have ge1 := ge 1 le_rfl (1 / point t θ) ⟨1/t, inv hr (hm.trans hR.1), by positivity,
      -θ, by change |-θ - 0| ≤ _; simpa using hθ, by
        simp [point, direction, SectorSpec.polarPoint, Complex.exp_neg, mul_comm]⟩
      (by rw [hn]; positivity) (by rw [hn]; exact inv hp hR.2.2)
    simp only [hn, Finset.sum_range_one, pow_zero, mul_one, pow_one, Nat.factorial_one,
      Nat.cast_one] at ge1
    rw [rayForm, norm_mul, dirNorm, mul_one, rest, reciprocal, InverseSpec.reciprocal,
      ← sub_div, norm_div, ptNorm tp]
    refine (div_le_div_of_nonneg_right ge1 tp.le).trans_eq ?_
    rw [Real.rpow_neg tp.le, Real.rpow_two]
    ring
  obtain ⟨hq,ht,hs⟩ := swap hb (hβ.trans he) lp hw
    (fun t h θ hθ => (dg t h θ hθ).continuousAt) rayI
  have eq := residue hw hq dg bg
  rw [eq] at hq hs
  have result := identify hb (hβ.trans he) (hB L (hR.1.le.trans hl)) ht hs
  exact ⟨hq,result.2,restore (lp.trans hw) result⟩

end JointExpansions.AN15.Watson
