import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEVITwoTimes
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_05
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
open MeasureTheory Set Filter
open scoped Interval Topology
namespace A056.Transport
open private curveAC curveCont slopeAbs from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_01
universe u
variable {Z : Type u} [MetricSpace Z] {F : Z → EReal} {k a b : ℝ} {f h : ℝ → Z}

private noncomputable abbrev tm (a b : ℝ) := volume.restrict (Ioo a b)
private noncomputable abbrev sq (a b : ℝ) := (tm a b).prod (tm a b)

private lemma onSquare {D : ℝ × ℝ → ℝ} (hd : ContinuousOn D (Icc a b ×ˢ Icc a b)) :
    Integrable D (sq a b) := by
  unfold sq tm
  rw [Measure.prod_restrict]
  exact (hd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma fubiniLE {U V : ℝ × ℝ → ℝ}
    (hu : AEStronglyMeasurable U (sq a b)) (hv : AEStronglyMeasurable V (sq a b))
    (h : ∀ᵐ r ∂tm a b, ∀ᵐ t ∂tm a b, U (t,r) ≤ V (t,r)) :
    ∀ᵐ z ∂sq a b, U z ≤ V z := by
  have sw : MeasurePreserving Prod.swap (sq a b) (sq a b) := Measure.measurePreserving_swap
  have eu := sw.quasiMeasurePreserving.ae_eq_comp hu.ae_eq_mk
  have ev := sw.quasiMeasurePreserving.ae_eq_comp hv.ae_eq_mk
  have aux : ∀ᵐ z ∂sq a b, hu.mk U z.swap ≤ hv.mk V z.swap := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (hu.measurable_mk.comp measurable_swap) (hv.measurable_mk.comp measurable_swap))).2
    filter_upwards [h, Measure.ae_ae_of_ae_prod eu, Measure.ae_ae_of_ae_prod ev] with r hr er fr
    filter_upwards [hr, er, fr] with t ht et ft
    exact le_trans (le_of_eq et.symm) (ht.trans (le_of_eq ft))
  filter_upwards [sw.quasiMeasurePreserving.ae aux, hu.ae_eq_mk, hv.ae_eq_mk] with z hz ez fz
  exact ez.le.trans (hz.trans fz.ge)

private lemma parts {D P : ℝ × ℝ → ℝ} (hab : a ≤ b)
    (hd : ContinuousOn D (Icc a b ×ˢ Icc a b)) (hp : Integrable P (sq a b))
    (hs : ∀ r ∈ Ioo a b, AbsolutelyContinuousOnInterval (fun t => D (t,r)) a b ∧
      ∀ᵐ t ∂tm a b, HasDerivAt (fun s => D (s,r)) (P (t,r)) t)
    (φ ψ : ℝ × ℝ → ℝ) (hc : Continuous φ) (hc' : Continuous ψ)
    (ht : ∀ r ∈ Ioo a b, φ (a,r) = 0 ∧ φ (b,r) = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s => φ (s,r)) (ψ (t,r)) t) :
    (∫ z, D z * ψ z ∂sq a b) = -(∫ z, P z * φ z ∂sq a b) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b) |>.prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun z => P z * φ z) (sq a b) := by
    apply hp.mul_bdd (c := C) hc.aestronglyMeasurable
    unfold sq tm
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact hC z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  unfold sq
  rw [integral_prod_symm (fun z => D z * ψ z) (onSquare (hd.mul hc'.continuousOn)), integral_prod_symm _ hi,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  obtain ⟨ha,hb,hder⟩ := ht r hr
  have e : deriv (fun s => φ (s,r)) = fun s => ψ (s,r) := funext fun s => (hder s).deriv
  have cd : ContDiff ℝ 1 (fun s => φ (s,r)) := by
    rw [contDiff_one_iff_deriv, e]
    exact ⟨fun s => (hder s).differentiableAt, hc'.comp (continuous_id.prodMk continuous_const)⟩
  have H := (hs r hr).1.integral_mul_deriv_eq_deriv_mul
    cd.contDiffOn.absolutelyContinuousOnInterval
  rw [e, ha, hb, mul_zero, mul_zero, sub_zero, zero_sub,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at H
  refine H.trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [(hs r hr).2] with t ht'
  exact congrArg (· * φ (t,r)) ht'.deriv

private lemma measurablePartial {D : ℝ × ℝ → ℝ} (hab : a ≤ b)
    (hd : ContinuousOn D (Icc a b ×ˢ Icc a b)) :
    ∃ P : ℝ × ℝ → ℝ, Measurable P ∧ ∀ r ∈ Ioo a b, ∀ t ∈ Ioo a b,
      P (t,r) = deriv (fun s => D (s,r)) t := by
  let c := fun x => max a (min x b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have cm : ∀ x, c x ∈ Icc a b :=
    fun x => ⟨le_max_left .., max_le hab (min_le_right ..)⟩
  have ce : ∀ x ∈ Icc a b, c x = x :=
    fun x hx => by simp [c, min_eq_left hx.2, max_eq_right hx.1]
  let G := fun r t => D (c t, c r)
  have hG : Continuous (Function.uncurry G) :=
    hd.comp_continuous ((hc.comp continuous_snd).prodMk (hc.comp continuous_fst))
      (fun z => ⟨cm _, cm _⟩)
  refine ⟨_, (measurable_deriv_with_param hG).comp measurable_swap, ?_⟩
  intro r hr t ht
  change deriv (G r) t = _
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  simp [G, ce s hs, ce r (Ioo_subset_Icc_self hr)]

private lemma slice {y : Z} {C : ℝ} (hab : a ≤ b) (hf : AC f a b)
    (hb : ∀ t ∈ Icc a b, dist (f t) y ≤ C) :
    let d := fun t => dist (f t) y ^ 2 / 2
    AbsolutelyContinuousOnInterval d a b ∧
    ∀ᵐ t ∂tm a b, HasDerivAt d (deriv d t) t ∧
      |deriv d t| ≤ C * metricSpeed f (Icc a b) t := by
  intro d
  obtain ⟨g,hg⟩ := hf
  obtain ⟨hs,hc,_⟩ := metricSpeed_minimal le_rfl hg
  let w := fun t => dist (f t) y
  have hw : AbsolutelyContinuousOnInterval w a b := by
    apply curveAC hab ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
      (hg.1.integrable le_rfl))
    intro s h₁ t h₂ hst
    rw [Real.dist_eq]
    exact (abs_dist_sub_le _ _ y).trans (hg.2.2 s h₁ t h₂ hst)
  constructor
  · have e : d = fun x => (2:ℝ)⁻¹ * (w * w) x := by
      ext x
      simp [d,w,pow_two,div_eq_inv_mul]
    rw [e]
    exact (hw.mul hw).const_mul _
  have hd : ∀ᵐ t ∂tm a b, DifferentiableAt ℝ w t := by
    unfold tm
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hw.ae_differentiableAt] with t ht hi
    exact ht (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hi)
  filter_upwards [hd, hs, hc.2.1, ae_restrict_mem measurableSet_Ioo] with t ht hv _hn hi
  have hle : |deriv w t| ≤ metricSpeed f (Icc a b) t :=
    le_of_tendsto_of_tendsto (slopeAbs ht.hasDerivAt) hv.2
      (.of_forall fun x => div_le_div_of_nonneg_right
        (abs_dist_sub_le (f (t+x)) (f t) y) (abs_nonneg x))
  have hder : HasDerivAt d (w t * deriv w t) t := by
    have H := (ht.hasDerivAt.mul ht.hasDerivAt).div_const 2
    rw [show deriv w t * w t + w t * deriv w t = 2 * (w t * deriv w t) by ring,
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at H
    simpa only [d,w,pow_two,Pi.mul_apply] using H
  rw [hder.deriv, abs_mul, abs_of_nonneg (show 0 ≤ w t from dist_nonneg)]
  exact ⟨hder, mul_le_mul (hb t (Ioo_subset_Icc_self hi)) hle (abs_nonneg _)
    (dist_nonneg.trans (hb t (Ioo_subset_Icc_self hi)))⟩

private noncomputable abbrev halfDist (f h : ℝ → Z) (z : ℝ × ℝ) :=
  dist (f z.1) (h z.2) ^ 2 / 2

private lemma buildPartial (hab : a ≤ b) (hf : AC f a b)
    (hc : ContinuousOn (fun z : ℝ × ℝ => dist (f z.1) (h z.2)) (Icc a b ×ˢ Icc a b)) :
    ∃ P, SquarePartial (halfDist f h) P a b (metricSpeed f (Icc a b)) := by
  have hd : ContinuousOn (halfDist f h) (Icc a b ×ˢ Icc a b) :=
    (hc.pow 2).div_const _
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  obtain ⟨P,hp,he⟩ := measurablePartial hab hd
  let g := metricSpeed f (Icc a b)
  have hs : ∀ r ∈ Ioo a b, AbsolutelyContinuousOnInterval (fun t => halfDist f h (t,r)) a b ∧
      ∀ᵐ t ∂tm a b, HasDerivAt (fun s => halfDist f h (s,r)) (P (t,r)) t ∧
        |P (t,r)| ≤ |C| * g t := by
    intro r hr
    obtain ⟨ha,hder⟩ := slice (y := h r) (C := |C|) hab hf (fun t ht => by
      have H := hC (t,r) ⟨ht,Ioo_subset_Icc_self hr⟩
      rw [Real.norm_eq_abs] at H
      exact (le_abs_self _).trans (H.trans (le_abs_self C)))
    refine ⟨ha, ?_⟩
    filter_upwards [hder, ae_restrict_mem measurableSet_Ioo] with t ht hi
    rw [he r hr t hi]
    exact ht
  obtain ⟨q,hq⟩ := hf
  have gi : Integrable g (tm a b) :=
    (metricSpeed_minimal le_rfl hq).2.1.1.integrable le_rfl
  have bound : Integrable (fun z : ℝ × ℝ => |C| * g z.1) (sq a b) :=
    (gi.comp_fst (tm a b)).const_mul _
  have pi : Integrable P (sq a b) := by
    apply bound.mono' hp.aestronglyMeasurable
    apply fubiniLE hp.aestronglyMeasurable.norm bound.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    filter_upwards [(hs r hr).2] with t ht
    exact ht.2
  exact ⟨P,hp,pi,⟨|C|,abs_nonneg _,hs⟩,parts hab hd pi fun r hr =>
    ⟨(hs r hr).1, (hs r hr).2.mono fun _ ht => ht.1⟩⟩

private lemma energyInt (hf : EVI F k f) (ha : 0 < a) :
    Integrable (fun t => (F (f t)).toReal) (tm a b) :=
  ((hf.2.2.2.1.mono_set (show Icc a b ⊆ Ioi 0 from fun _ ht => ha.trans_le ht.1)
    ).integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma comparison (hf : EVI F k f) (hh : EVI F k h) (ha : 0 < a)
    (hd : ContinuousOn (halfDist f h) (Icc a b ×ˢ Icc a b))
    {P : ℝ × ℝ → ℝ} (hp : SquarePartial (halfDist f h) P a b (metricSpeed f (Icc a b))) :
    ∀ᵐ z ∂sq a b, P z + k * halfDist f h z ≤ (F (h z.2)).toReal - (F (f z.1)).toReal := by
  obtain ⟨_,pi,⟨_,_,hs⟩,_⟩ := hp
  have sub : Ioo a b ⊆ Ioi 0 := fun _ ht => ha.trans ht.1
  apply fubiniLE (pi.add ((onSquare hd).const_mul k)).aestronglyMeasurable
    (((energyInt hh ha).comp_snd (tm a b)).sub
      ((energyInt hf ha).comp_fst (tm a b))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset sub hh.2.2.1] with r hr hfin
  filter_upwards [(hs r hr).2,
    ae_restrict_of_ae_restrict_of_subset sub (hf.2.2.2.2 (h r) hfin)] with t ht he
  obtain ⟨v,hv,hle⟩ := he
  have eq := ht.1.unique (hv.div_const 2)
  change P (t,r) + k * (dist (f t) (h r) ^ 2 / 2) ≤ _
  rw [eq, show k * (dist (f t) (h r) ^ 2 / 2) = k / 2 * dist (f t) (h r) ^ 2 by ring]
  exact hle

private lemma acContinuous (hab : a ≤ b) (hf : AC f a b) : ContinuousOn f (Icc a b) := by
  obtain ⟨g,hg⟩ := hf
  exact curveCont hab ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
    (hg.1.integrable le_rfl)) hg.2.2

private lemma distContinuous (hab : a ≤ b) (hf : AC f a b) (hh : AC h a b) :
    ContinuousOn (fun z : ℝ × ℝ => dist (f z.1) (h z.2)) (Icc a b ×ˢ Icc a b) :=
  by
    have u : ContinuousOn (f ∘ Prod.fst) (Icc a b ×ˢ Icc a b) :=
      (acContinuous hab hf).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have v : ContinuousOn (h ∘ Prod.snd) (Icc a b ×ˢ Icc a b) :=
      (acContinuous hab hh).comp continuous_snd.continuousOn (fun _ hz => hz.2)
    intro z hz
    exact Tendsto.dist (u z hz) (v z hz)

theorem eviTwoTimes : Expected.eviTwoTimes.{u} := by
  intro Z m F k f h hf hh a b ha hab D μ
  have sub : Icc a b ⊆ Ioi 0 := fun _ ht => ha.trans_le ht.1
  have af := hf.2.1 a b hab.le sub
  have ah := hh.2.1 a b hab.le sub
  have cf := distContinuous hab.le af ah
  have ch := distContinuous hab.le ah af
  have df : ContinuousOn (halfDist f h) (Icc a b ×ˢ Icc a b) := (cf.pow 2).div_const _
  have dh : ContinuousOn (halfDist h f) (Icc a b ×ˢ Icc a b) := (ch.pow 2).div_const _
  obtain ⟨P,hp⟩ := buildPartial hab.le af cf
  obtain ⟨Q,hq⟩ := buildPartial hab.le ah ch
  have e : D ∘ Prod.swap = halfDist h f := by
    funext z
    simp only [D, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, halfDist, dist_comm (h z.1)]
  refine ⟨df,P,Q,hp,by rw [e]; exact hq,?_⟩
  have sw : MeasurePreserving Prod.swap (sq a b) (sq a b) := Measure.measurePreserving_swap
  filter_upwards [comparison hf hh ha df hp,
    sw.quasiMeasurePreserving.ae (comparison hh hf ha dh hq)] with z hz hz'
  rw [← e] at hz'
  change P z + k * D z ≤ _ at hz
  change Q z.swap + k * D z ≤ (F (f z.1)).toReal - (F (h z.2)).toReal at hz'
  linarith only [hz,hz']

end A056.Transport
