import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEVITwoTimes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter
open scoped Interval Topology
namespace A056.Transport
open private curveAC from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_01
open private energyInt acContinuous slice from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEVITwoTimes
universe u
variable {Z : Type u} [MetricSpace Z] {F : Z → EReal} {k a b x y : ℝ} {f h : ℝ → Z}

private noncomputable abbrev en (F : Z → EReal) (f : ℝ → Z) (r : ℝ) := (F (f r)).toReal
private noncomputable abbrev D (f h : ℝ → Z) (r : ℝ) := dist (f r) (h r) ^ 2 / 2

private lemma diagAC (hab : a ≤ b) (hf : AC f a b) (hh : AC h a b) :
    AbsolutelyContinuousOnInterval (D f h) a b := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨l,hl⟩ := hh
  have gi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hg.1.integrable le_rfl)
  have li := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hl.1.integrable le_rfl)
  have hw : AbsolutelyContinuousOnInterval (fun r => dist (f r) (h r)) a b := by
    apply curveAC hab (gi.add li)
    intro s hs t ht hst
    have sub := uIcc_subset_uIcc
      (show s ∈ uIcc a b by rwa [uIcc_of_le hab]) (show t ∈ uIcc a b by rwa [uIcc_of_le hab])
    rw [intervalIntegral.integral_add (gi.mono_set sub) (li.mono_set sub)]
    exact (dist_dist_dist_le ..).trans (add_le_add (hg.2.2 s hs t ht hst) (hl.2.2 s hs t ht hst))
  unfold D
  simpa only [D, pow_two, div_eq_inv_mul, Pi.mul_def] using (hw.mul hw).const_mul (2:ℝ)⁻¹

private lemma integrated (hf : EVI F k f) (hx : 0 < x) (hxy : x ≤ y)
    {z : Z} (hz : F z ≠ ⊤) {c : ℝ}
    (hc : ∀ r ∈ Icc x y, c ≤ k * (dist (f r) z ^ 2 / 2)) :
    dist (f y) z ^ 2 / 2 - dist (f x) z ^ 2 / 2 + (∫ r in x..y, en F f r)
      ≤ (y-x) * ((F z).toReal - c) := by
  have sub : Icc x y ⊆ Ioi 0 := fun _ hr => hx.trans_le hr.1
  have ac := hf.2.1 x y hxy sub
  have co : ContinuousOn (fun t => dist (f t) z) (Icc x y) := fun t ht =>
    Tendsto.dist (acContinuous hxy ac t ht) tendsto_const_nhds
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn co
  have hd := (slice (y := z) (C := M) hxy ac (fun t ht =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM t ht))).1
  have he : IntervalIntegrable (en F f) volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := en F f) hxy enorm_ne_top enorm_ne_top).2 (energyInt hf hx)
  rw [← hd.integral_deriv_eq_sub, ← intervalIntegral.integral_add hd.intervalIntegrable_deriv he,
    ← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_ae_restrict hxy (hd.intervalIntegrable_deriv.add he)
    intervalIntegrable_const
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset sub (hf.2.2.2.2 z hz)] with r hr hv
  obtain ⟨v,hv,hle⟩ := hv
  simp only [(hv.div_const 2).deriv, en]
  linarith [hc r hr]

private lemma nearLow {g : ℝ → ℝ} (gi : IntervalIntegrable g volume a b)
    (hx : x ∈ Ioo a b) (hd : HasDerivAt (fun y => ∫ r in x..y, g r) (g x) x)
    {ε : ℝ} (he : 0 < ε) {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume.restrict (Ioi x), p y)
    {q : ℝ → Prop} (hq : ∀ᶠ y in 𝓝[>] x, q y) :
    ∃ y, x < y ∧ q y ∧ p y ∧ g y ≤ g x + ε := by
  obtain ⟨d,hd',hs⟩ := Metric.mem_nhdsWithin_iff.mp hq
  have ht := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have ball : ∀ᶠ t in 𝓝 x, t ∈ Metric.ball x d := Metric.ball_mem_nhds x hd'
  have aux : ∀ᶠ t in 𝓝[>] x, x < t ∧ t < b ∧ t ∈ Metric.ball x d ∧ slope (fun y => ∫ r in x..y, g r) x t < g x + ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx.2),
      ball.filter_mono nhdsWithin_le_nhds, ht.eventually (gt_mem_nhds (show g x < g x + ε by linarith))] with t ht1 ht2 ht3 ht4
    exact ⟨ht1,ht2,ht3,ht4⟩
  obtain ⟨t,hxt,hb,htd,hlt⟩ := aux.exists
  change x < t at hxt
  rw [slope_def_field, intervalIntegral.integral_same, sub_zero, div_lt_iff₀ (sub_pos.mpr hxt)] at hlt
  by_contra! H
  have sub : uIcc x t ⊆ uIcc a b := by
    rw [uIcc_of_le hxt.le, uIcc_of_le (hx.1.trans hx.2).le]
    exact Icc_subset_Icc hx.1.le hb.le
  have hl : (∫ _ in x..t, g x + ε) ≤ ∫ r in x..t, g r := by
    apply intervalIntegral.integral_mono_ae_restrict hxt.le intervalIntegrable_const (gi.mono_set sub)
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc' (measure_singleton _) (measure_singleton _)).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hp] with r hr pr
    exact (H r hr.1 (hs ⟨by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hr.1)]
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hxt)] at htd
      linarith [hr.2],hr.1⟩) pr).le
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl
  linarith

private lemma nearby (cf : ContinuousAt f x) (ch : ContinuousAt h x)
    {c : ℝ} (hc : c < k * D f h x) :
    ∀ᶠ y in 𝓝[>] x, ∀ r ∈ Icc x y, ∀ s ∈ Icc x y,
      c ≤ k * (dist (f r) (h s) ^ 2 / 2) := by
  let G := fun z : ℝ × ℝ => k * (dist (f z.1) (h z.2) ^ 2 / 2)
  have co : ContinuousAt G (x,x) := by
    exact continuousAt_const.mul ((((cf.comp continuousAt_fst).dist
      (ch.comp continuousAt_snd)).pow 2).div_const _)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (co.preimage_mem_nhds (lt_mem_nhds hc))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show x < x + δ by linarith))] with y hy
  intro r hr s hs
  have hm : (r,s) ∈ Metric.ball (x,x) δ := by
    change y < x + δ at hy
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith [hr.1,hr.2,hs.1,hs.2]
  exact le_of_lt (show c < G (r,s) from hb hm)

-- Integrate first against h(x), then against f(y). Choose the end time y
-- using differentiation of the primitive of the first energy.
private lemma diagBound (hf : EVI F k f) (hh : EVI F k h)
    (hx : x ∈ Ioo a b) (hx0 : 0 < x) (cf : ContinuousAt f x) (ch : ContinuousAt h x)
    (fin : F (h x) ≠ ⊤) (gi : IntervalIntegrable (en F f) volume a b)
    (df : HasDerivAt (fun y => ∫ r in x..y, en F f r) (en F f x) x)
    (dh : HasDerivAt (fun y => ∫ r in x..y, en F h r) (en F h x) x)
    {v : ℝ} (dd : HasDerivAt (D f h) v x) :
    v + 2*k*D f h x ≤ 0 := by
  by_contra! hv
  let ε := (v + 2*k*D f h x) / 4
  have he : 0 < ε := by unfold ε; linarith
  let c := k * D f h x - ε
  have hn := nearby cf ch (show c < k * D f h x by unfold c; linarith)
  have ht := ((dd.add df).add dh).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have hl := ht.eventually (lt_mem_nhds
    (show v + en F f x + en F h x - ε < v + en F f x + en F h x by linarith))
  obtain ⟨y,hxy,⟨hy,hs⟩,fy,ey⟩ := nearLow gi hx df he
    (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx0.le) hf.2.2.1) (hn.and hl)
  have h1 := integrated hf hx0 hxy.le fin (c := c)
    (fun r hr => hy r hr x (left_mem_Icc.mpr hxy.le))
  have h2 := integrated hh hx0 hxy.le fy (c := c) (fun r hr => by
    rw [dist_comm]; exact hy y (right_mem_Icc.mpr hxy.le) r hr)
  rw [dist_comm (h y), dist_comm (h x)] at h2
  change v + en F f x + en F h x - ε < slope _ x y at hs
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hxy)] at hs
  simp only [Pi.add_apply, intervalIntegral.integral_same, add_zero] at hs
  have hm := mul_le_mul_of_nonneg_left ey (sub_nonneg.mpr hxy.le)
  have hp := mul_pos (sub_pos.mpr hxy) he
  unfold c at h1 h2
  unfold ε at *
  simp only [D,en] at *
  linarith only [hs,h1,h2,hm,hp]

private lemma positiveTime (hf : EVI F k f) (hh : EVI F k h) (ha : 0 < a) (hab : a ≤ b) :
    dist (f b) (h b) ≤ Real.exp (-k * (b-a)) * dist (f a) (h a) := by
  have sub : Icc a b ⊆ Ioi 0 := fun _ ht => ha.trans_le ht.1
  have af := hf.2.1 a b hab sub
  have ah := hh.2.1 a b hab sub
  have ad := diagAC hab af ah
  have gi : IntervalIntegrable (en F f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := en F f) hab enorm_ne_top enorm_ne_top).2
      (energyInt hf ha)
  have li : IntervalIntegrable (en F h) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := en F h) hab enorm_ne_top enorm_ne_top).2
      (energyInt hh ha)
  let w := fun r => Real.exp (2*k*(r-b))
  have cw : ContDiff ℝ 1 w := by unfold w; fun_prop
  have aw := cw.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := b)
  have ac := aw.mul ad
  have der : deriv (w * D f h) ≤ᵐ[volume.restrict (Icc a b)] (fun _ => 0) := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc' (measure_singleton _) (measure_singleton _)).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae gi.ae_hasDerivAt_integral, ae_restrict_of_ae li.ae_hasDerivAt_integral,
      ae_restrict_of_ae ad.ae_differentiableAt,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans sub) hh.2.2.1]
      with x hx df dh dd fin
    have hu : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx
    have n := Icc_mem_nhds hx.1 hx.2
    have bd := diagBound hf hh hx (ha.trans hx.1) ((acContinuous hab af).continuousAt n)
      ((acContinuous hab ah).continuousAt n) fin gi (df hu x hu) (dh hu x hu)
      (dd hu).hasDerivAt
    have dw : HasDerivAt w (w x * (2*k)) x := by
      simpa only [w,mul_one] using (((hasDerivAt_id' x).sub_const b).const_mul (2*k)).exp
    rw [(dw.mul (dd hu).hasDerivAt).deriv]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ w x from (Real.exp_pos _).le) bd]
  have hi := intervalIntegral.integral_mono_ae_restrict hab ac.intervalIntegrable_deriv
    intervalIntegrable_const der
  rw [ac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_zero, sub_nonpos] at hi
  simp only [Pi.mul_apply,w,D,sub_self,mul_zero,Real.exp_zero,one_mul] at hi
  rw [show 2*k*(a-b) = -k*(b-a) + -k*(b-a) by ring, Real.exp_add] at hi
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le dist_nonneg)
  linarith only [hi]

theorem eviContraction : Expected.eviContraction.{u} := by
  intro Z m F k f h hf hh tf th s t hs hst
  rcases hs.eq_or_lt with rfl | hs'
  · rcases hst.eq_or_lt with rfl | ht
    · simp
    have id0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have lim := ((tendsto_const_nhds (x := -k)).mul
      ((tendsto_const_nhds (x := t)).sub id0)).rexp.mul (tf.dist th)
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with r hr hr'
    exact positiveTime hf hh hr (le_of_lt hr')
  exact positiveTime hf hh hs' hst

end A056.Transport
