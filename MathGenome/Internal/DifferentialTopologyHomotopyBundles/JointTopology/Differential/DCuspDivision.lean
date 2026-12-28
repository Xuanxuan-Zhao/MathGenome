import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.CompMul
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCuspDivision
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_5
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace JointTopology.SurfaceGerm.Cusp
open Filter Topology Set ContDiff
noncomputable section

private def rescale (g : Scalar) (a b : ℝ) : Scalar :=
  fun p => b * (g (a*p.1,p.2) - g (a*p.1,0))

private lemma rescaleY (g : Scalar) (a b : ℝ) :
    Y (rescale g a b) = fun p => b * Y g (a*p.1,p.2) := by
  funext p
  unfold Y rescale
  simp only [deriv_const_mul_field, deriv_sub_const]

private lemma axisSmooth {g : Scalar} (hg : SmoothNear g 0) (a : ℝ)
    (p : Plane) (hp : p.1 = 0) :
    SmoothNear (fun z : Plane => g (a*z.1,0)) p := by
  have h : ContDiff ℝ ∞ (fun z : Plane => (a*z.1,(0:ℝ))) := by fun_prop
  have ht := h.continuous.continuousAt (x := p) |>.tendsto
  simp only [hp,mul_zero] at ht
  filter_upwards [ht.eventually hg] with z hz
  exact hz.comp z h.contDiffAt

private lemma normalChange {g : Scalar} (hg : SmoothNear g 0)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    RightLeft (GraphMap g) 0 (GraphMap (rescale g a b)) 0 := by
  refine ⟨fun z => (z.1/a,z.2), fun z => (z.1/a,b*(z.2-g (z.1,0))),
    ⟨by simp, Eventually.of_forall (fun z => by fun_prop),
      fun z => (a*z.1,z.2), Eventually.of_forall (fun z => by fun_prop),
      Eventually.of_forall (fun z => by simp [mul_div_cancel₀ _ ha]),
      Eventually.of_forall (fun z => by simp [mul_div_cancel_left₀ _ ha])⟩, ?_, ?_⟩
  · refine ⟨by simp [GraphMap,rescale,show g 0 = g (0,0) from rfl], ?_, fun z => (a*z.1,z.2/b + g (a*z.1,0)), ?_,
      Eventually.of_forall (fun z => by simp [mul_div_cancel₀ _ ha,mul_div_cancel_left₀ _ hb]),
      Eventually.of_forall (fun z => by simp [mul_div_cancel_left₀ _ ha,mul_div_cancel₀ _ hb])⟩
    · have h := axisSmooth hg 1 (GraphMap g 0) rfl
      simp only [one_mul] at h
      filter_upwards [h] with z hz
      exact (contDiffAt_fst.div_const a).prodMk
        (contDiffAt_const.mul (contDiffAt_snd.sub hz))
    · filter_upwards [axisSmooth hg a (GraphMap (rescale g a b) 0) rfl] with z hz
      exact (contDiffAt_const.mul contDiffAt_fst).prodMk
        ((contDiffAt_snd.div_const b).add hz)
  · exact Eventually.of_forall fun z => by simp [GraphMap,rescale,mul_div_cancel₀ _ ha]

theorem normalize : Contracts.normalize := by
  intro g hyp
  obtain ⟨hg,h1,h2,hx,h3⟩ := hyp
  let b := 6 / Y (Y (Y g)) 0
  let a := (b * X (Y g) 0)⁻¹
  have hb : b ≠ 0 := div_ne_zero (by norm_num) h3
  have ha : a ≠ 0 := inv_ne_zero (mul_ne_zero hb hx)
  refine ⟨rescale g a b, ⟨?_, by simp [rescale], ?_, ?_, ?_, ?_⟩,normalChange hg ha hb⟩
  · have h : ContDiff ℝ ∞ (fun z : Plane => (a*z.1,z.2)) := by fun_prop
    have ht := h.continuous.continuousAt (x := 0) |>.tendsto
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero] at ht
    filter_upwards [ht.eventually hg,axisSmooth hg a 0 rfl] with z hz hw
    exact contDiffAt_const.mul ((hz.comp z h.contDiffAt).sub hw)
  · rw [rescaleY]; simp [show Y g (0,0) = 0 from h1]
  · rw [rescaleY]
    change deriv (fun t => b * Y g (a*0,t)) 0 = 0
    rw [mul_zero, deriv_const_mul_field]
    exact (congrArg (b * ·) h2).trans (mul_zero _)
  · rw [rescaleY]
    change deriv (fun t => b * Y g (a*t,0)) 0 = 1
    rw [deriv_const_mul_field, deriv_comp_mul_left a (fun t => Y g (t,0)),mul_zero]
    change b * (a * X (Y g) 0) = 1
    unfold a
    field_simp
  · rw [rescaleY]
    change deriv (fun t => deriv (fun u => b * Y g (a*0,u)) t) 0 = 6
    simp only [mul_zero,deriv_const_mul_field]
    change b * Y (Y (Y g)) 0 = 6
    exact div_mul_cancel₀ _ h3

def coeffB (ro wo : Scalar) : Scalar :=
  fun p => ro (p.1,-p.2/3) / wo (p.1,-p.2/3)

def coeffA (re ro we wo : Scalar) : Scalar :=
  fun p => re (p.1,-p.2/3) - coeffB ro wo p * we (p.1,-p.2/3)

private def pull (f : Scalar) : Scalar := fun p => f (p.1,-p.2/3)

private lemma pullSmooth {s : ℝ} {f : Scalar} (h : SmoothNear f (s,0)) :
    SmoothNear (pull f) (s,0) := by
  have c : ContDiff ℝ ∞ (fun p : Plane => (p.1,-p.2/3)) := by fun_prop
  have t := c.continuous.continuousAt (x := (s,0)) |>.tendsto
  simp only [neg_zero,zero_div] at t
  filter_upwards [t.eventually h] with z hz
  exact hz.comp z c.contDiffAt

private lemma along {s : ℝ} {f : Scalar} (h : SmoothNear f (s,0)) :
    HasDerivAt (fun t => f (s,t)) (Y f (s,0)) 0 :=
  ((h.self_of_nhds.comp (0:ℝ) (f := fun t => (s,t))
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt

private lemma pullZero {s : ℝ} {f : Scalar} (h : SmoothNear f (s,0)) (hz : doubleZero f s) :
    doubleZero (pull f) s := by
  refine ⟨by simp [pull,hz.1],?_⟩
  have d : HasDerivAt (fun t : ℝ => -t/3) (-1/3) 0 := (hasDerivAt_id' _).neg.div_const _
  have e := along h
  rw [hz.2] at e
  have k : HasDerivAt (fun t => f (s,t)) 0 (-(0:ℝ)/3) := by simpa using e
  simpa [Y,pull,Function.comp_def] using (k.comp 0 d).deriv


theorem coefficients {g y we wo re ro : Scalar} (h : Restrictions g y we wo re ro)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    SmoothNear (coeffA re ro we wo) (s,0) ∧ SmoothNear (coeffB ro wo) (s,0) ∧
    doubleZero (coeffA re ro we wo) s ∧ doubleZero (coeffB ro wo) s ∧
    ∀ᶠ p in 𝓝 (s,(0:ℝ)), rem g (-3*p.2^2,y p) =
      coeffA re ro we wo (p.1,-3*p.2^2) +
      coeffB ro wo (p.1,-3*p.2^2) * X (path g p.1) (-3*p.2^2,y p) := by
  obtain ⟨he,ho,hr,ht,h1,hr0,ht0,hc⟩ := h s hs
  have hn : wo (s,0) ≠ 0 := h1 ▸ one_ne_zero
  have hp : pull wo (s,0) ≠ 0 := by simpa [pull] using hn
  have hb : SmoothNear (coeffB ro wo) (s,0) := by
    filter_upwards [pullSmooth ht,pullSmooth ho,
      (pullSmooth ho).self_of_nhds.continuousAt.eventually_ne hp] with z hz hw hnz
    exact hz.div hw hnz
  have hz := pullZero ht ht0
  have hb0 : doubleZero (coeffB ro wo) s := by
    refine ⟨div_eq_zero_iff.mpr (.inl hz.1),?_⟩
    have d := (along (pullSmooth ht)).div (along (pullSmooth ho)) hp
    rw [hz.1,hz.2,zero_mul,zero_mul,sub_zero,zero_div] at d
    exact d.deriv
  refine ⟨?_,hb,?_,hb0,?_⟩
  · filter_upwards [pullSmooth hr,hb,pullSmooth he] with z ha hbb hw
    exact ha.sub (hbb.mul hw)
  · have ha := pullZero hr hr0
    change doubleZero (pull re - coeffB ro wo * pull we) s
    refine ⟨by simp [ha.1,hb0.1],?_⟩
    have d := (along (pullSmooth hr)).sub ((along hb).mul (along (pullSmooth he)))
    rw [ha.2,hb0.2,hb0.1,zero_mul,zero_mul,add_zero,sub_zero] at d
    exact d.deriv
  · have tq : Tendsto (fun p : Plane => (p.1,p.2^2)) (𝓝 (s,0)) (𝓝 (s,0)) := by
      simpa using (continuous_fst.prodMk ((continuous_snd (X := ℝ) (Y := ℝ)).pow 2)).tendsto (s,0)
    filter_upwards [hc,tq.eventually (ho.self_of_nhds.continuousAt.eventually_ne hn)]
      with p heq hne
    change wo (p.1,p.2^2) ≠ 0 at hne
    simp only [heq.1,heq.2,coeffA,coeffB,show -(-3*p.2^2)/3 = p.2^2 by ring]
    field_simp
    ring

private lemma splitEvenOdd (f : Scalar)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, SmoothNear f (s,0)) :
    ∃ e o : Scalar, ∀ s ∈ Icc (0:ℝ) 1, SmoothNear e (s,0) ∧ SmoothNear o (s,0) ∧
      o (s,0) = Y f (s,0) ∧
      ∀ᶠ p in 𝓝 (s,(0:ℝ)), f p = e (p.1,p.2^2) + p.2 * o (p.1,p.2^2) := by
  let W := interior {p | ContDiffAt ℝ ∞ f p}
  have hw : Icc (0:ℝ) 1 ×ˢ {(0:ℝ)} ⊆ W := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (hf s hs)
  obtain ⟨U,V,e,o,hu,iu,_,hv,iv,he,ho,h⟩ :=
    JointTopology.Differential.evenOddDivision 0 1 W isOpen_interior hw f
      (fun p hp => (show ContDiffAt ℝ ∞ f p from interior_subset hp).contDiffWithinAt)
  refine ⟨e,o,fun s hs => ?_⟩
  have hi : (s,(0:ℝ)) ∈ Icc (0:ℝ) 1 ×ˢ {0} := ⟨hs,rfl⟩
  have se : SmoothNear e (s,0) := (hv.eventually_mem (iv hi)).mono fun _ hp =>
    he.contDiffAt (hv.mem_nhds hp)
  have so : SmoothNear o (s,0) := (hv.eventually_mem (iv hi)).mono fun _ hp =>
    ho.contDiffAt (hv.mem_nhds hp)
  have eq := (hu.eventually_mem (iu hi)).mono fun p hp => (h p hp).2
  refine ⟨se,so,?_,eq⟩
  have ds : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa [Pi.pow_def] using (hasDerivAt_id' (0:ℝ)).pow 2
  have de := along se
  have dO := along so
  have ce := (show HasDerivAt (fun t => e (s,t)) (Y e (s,0)) ((0:ℝ)^2) by simpa using de).comp (h := fun t : ℝ => t^2) 0 ds
  have co := (show HasDerivAt (fun t => o (s,t)) (Y o (s,0)) ((0:ℝ)^2) by simpa using dO).comp (h := fun t : ℝ => t^2) 0 ds
  have dd := ce.add ((hasDerivAt_id' (0:ℝ)).mul co)
  have t : Tendsto (fun u : ℝ => (s,u)) (𝓝 0) (𝓝 (s,0)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have d : HasDerivAt (fun u => f (s,u)) (o (s,0)) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ (show (fun u => f (s,u)) =ᶠ[𝓝 (0:ℝ)]
      (fun u => e (s,u^2) + u * o (s,u^2)) from t.eventually eq)
    simpa [Function.comp_def,Pi.add_def,Pi.mul_def] using dd
  exact d.deriv.symm

private def timesSquare (f : Scalar) : Scalar := fun p => p.2^2 * f p

private lemma timesSquareJet {s : ℝ} {f : Scalar} (hf : SmoothNear f (s,0)) :
    SmoothNear (timesSquare f) (s,0) ∧ doubleZero (timesSquare f) s := by
  refine ⟨hf.mono (fun _ h => (contDiffAt_snd.pow 2).mul h), by simp [timesSquare], ?_⟩
  have d := ((hasDerivAt_id' (0:ℝ)).pow 2).mul (along hf)
  simpa [Y,timesSquare,Pi.pow_def,Pi.mul_def] using d.deriv

def onCurveX (g y : Scalar) : Scalar :=
  fun p => X (path g p.1) (-3*p.2^2,y p)

theorem restrictionsOfFactor {g y q : Scalar}
    (hw : ∀ s ∈ Icc (0:ℝ) 1, SmoothNear (onCurveX g y) (s,0) ∧
      Y (onCurveX g y) (s,0) = 1)
    (hq : ∀ s ∈ Icc (0:ℝ) 1, SmoothNear q (s,0) ∧
      ∀ᶠ p in 𝓝 (s,(0:ℝ)), rem g (-3*p.2^2,y p) = p.2^4 * q p) :
    ∃ we wo re ro : Scalar, Restrictions g y we wo re ro := by
  obtain ⟨we,wo,hw'⟩ := splitEvenOdd _ (fun s hs => (hw s hs).1)
  obtain ⟨e,o,he'⟩ := splitEvenOdd _ (fun s hs => (hq s hs).1)
  refine ⟨we,wo,timesSquare e,timesSquare o,fun s hs => ?_⟩
  obtain ⟨he,ho,_,heq⟩ := he' s hs
  obtain ⟨ha,hb,hb0,hwq⟩ := hw' s hs
  obtain ⟨her,hez⟩ := timesSquareJet he
  obtain ⟨hor,hoz⟩ := timesSquareJet ho
  refine ⟨ha,hb,her,hor,hb0.trans (hw s hs).2,hez,hoz,?_⟩
  filter_upwards [heq, hwq, (hq s hs).2] with p hp hwv hr
  refine ⟨hwv,?_⟩
  rw [hr,hp]
  simp only [timesSquare]
  ring

private lemma xeq {g : Scalar} {p : Plane} (h : ContDiffAt ℝ ∞ g p) :
    X g p = fderiv ℝ g p (1,0) := by
  have d : HasDerivAt (fun x : ℝ => (x,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (t,p.2)) p.1 d).deriv

private lemma yeq {g : Scalar} {p : Plane} (h : ContDiffAt ℝ ∞ g p) :
    Y g p = fderiv ℝ g p (0,1) := by
  have d : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (p.1,t)) p.2 d).deriv

lemma smoothX {g : Scalar} {p : Plane} (h : SmoothNear g p) : SmoothNear (X g) p := by
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz
  exact ((hz.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1,0) : Plane)))).congr_of_eventuallyEq
      (hz.mono fun _ hw => xeq hw)

lemma smoothY {g : Scalar} {p : Plane} (h : SmoothNear g p) : SmoothNear (Y g) p := by
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz
  exact ((hz.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : Plane)))).congr_of_eventuallyEq
      (hz.mono fun _ hw => yeq hw)

lemma mixed {g : Scalar} (h : SmoothNear g 0) : Y (X g) 0 = X (Y g) 0 := by
  have hd := ((h.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have dx : HasDerivAt (fun x : ℝ => (x,(0:ℝ))) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have dy : HasDerivAt (fun y : ℝ => ((0:ℝ),y)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have ex := (hd.comp_hasDerivAt (f := fun t => (t,0)) 0 dx).clm_apply (hasDerivAt_const 0 ((0,1):Plane))
  have ey := (hd.comp_hasDerivAt (f := fun t => (0,t)) 0 dy).clm_apply (hasDerivAt_const 0 ((1,0):Plane))
  have hx := ex.congr_of_eventuallyEq (show (fun t => Y g (t,0)) =ᶠ[𝓝 0] _ from
    (dx.continuousAt.tendsto.eventually h).mono fun _ hw => yeq hw)
  have hy := ey.congr_of_eventuallyEq (show (fun t => X g (0,t)) =ᶠ[𝓝 0] _ from
    (dy.continuousAt.tendsto.eventually h).mono fun _ hw => xeq hw)
  change deriv (fun t => X g (0,t)) 0 = deriv (fun t => Y g (t,0)) 0
  rw [hx.deriv,hy.deriv]
  simpa using h.self_of_nhds.isSymmSndFDerivAt (by simp) (0,1) (1,0)

lemma pathX {g : Scalar} {p : Plane} (hg : ContDiffAt ℝ ∞ g p) (s : ℝ) :
    X (path g s) p = p.2 + s * (X g p - p.2) := by
  have d : HasDerivAt (fun x => g (x,p.2)) (X g p) p.1 :=
    ((hg.comp p.1 (f := fun t => (t,p.2))
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
  have m : HasDerivAt (fun x => model (x,p.2)) p.2 p.1 := by
    simpa [model] using (((hasDerivAt_id' p.1).mul_const p.2).add_const (p.2^3))
  exact (m.add ((d.sub m).const_mul s)).deriv

theorem curveXJet {g v y : Scalar} (hg : Normal g) (hc : Curve g v y)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    SmoothNear (onCurveX g y) (s,0) ∧ Y (onCurveX g y) (s,0) = 1 := by
  obtain ⟨_,hy,_,h0,h1,_⟩ := hc s hs
  let k : Plane → Plane := fun p => (-3*p.2^2,y p)
  have hk : SmoothNear k (s,0) := hy.mono fun _ h =>
    (contDiffAt_const.mul (contDiffAt_snd.pow 2)).prodMk h
  have k0 : k (s,0) = 0 := by simp [k,h0]
  have tk := hk.self_of_nhds.continuousAt.tendsto
  rw [k0] at tk
  let w : Scalar := fun p => y p + p.1 * (X g (k p) - y p)
  have he : onCurveX g y =ᶠ[𝓝 (s,0)] w :=
    (tk.eventually hg.1).mono fun _ h => pathX h _
  constructor
  · filter_upwards [he.eventuallyEq_nhds,hy,hk,tk.eventually (smoothX hg.1)]
      with p hp hyy hkk hx
    exact (hyy.add (contDiffAt_fst.mul ((hx.comp p hkk).sub hyy))).congr_of_eventuallyEq hp
  · have dy := along hy
    rw [h1] at dy
    have da : HasDerivAt (fun t : ℝ => -3*t^2) 0 0 := by
      simpa [Pi.pow_def] using (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (-3))
    have dk : HasDerivAt (fun t => k (s,t)) (0,1) 0 := da.prodMk dy
    have hx := (smoothX hg.1).self_of_nhds
    have e : fderiv ℝ (X g) 0 (0,1) = 1 :=
      (yeq hx).symm.trans ((mixed hg.1).trans hg.2.2.2.2.1)
    have d := (hx.differentiableAt (by simp)).hasFDerivAt
    rw [← k0] at d e
    have dx := d.comp_hasDerivAt (f := fun t => k (s,t)) 0 dk
    rw [e] at dx
    have dw : HasDerivAt (fun t => w (s,t)) 1 0 := by
      simpa [w,Function.comp_def,Pi.add_def,Pi.sub_def] using
        dy.add ((dx.sub dy).const_mul s)
    have t : Tendsto (fun u : ℝ => (s,u)) (𝓝 0) (𝓝 (s,0)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    exact (dw.congr_of_eventuallyEq (show (fun u => onCurveX g y (s,u)) =ᶠ[𝓝 0] _
      from t.eventually he)).deriv

open private JointTopology.EvenJet.integralSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DEvenJet
open MeasureTheory
open scoped Interval

def quotientY (f : Scalar) : Scalar :=
  fun p => ∫ t in (0:ℝ)..1, Y f (p.1,t*p.2)

theorem divideY {f : Scalar} {s : ℝ} (hf : SmoothNear f (s,0)) :
    SmoothNear (quotientY f) (s,0) ∧
    (∀ᶠ p in 𝓝 (s,(0:ℝ)), f p = f (p.1,0) + p.2 * quotientY f p) := by
  let k := fun z : Plane × ℝ => (z.1.1,z.2*z.1.2)
  let W := interior {p | ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ (Y f) p}
  have hi : (s,(0:ℝ)) ∈ W := mem_interior_iff_mem_nhds.mpr (hf.and (smoothY hf))
  have hw : {(s,(0:ℝ))} ×ˢ Icc (0:ℝ) 1 ⊆ k ⁻¹' W := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    change p = (s,0) at hp
    subst p
    simpa [k] using hi
  have hk : ContDiff ℝ ∞ k := by unfold k; fun_prop
  obtain ⟨U,V,hu,_,hs,hv,hm⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_interior.preimage hk.continuous) hw
  have mem (p : Plane) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ f (p.1,t*p.2) ∧ ContDiffAt ℝ ∞ (Y f) (p.1,t*p.2) :=
    by have h : k (p,t) ∈ W := hm ⟨hp,hv ht⟩; have hh := interior_subset h; exact hh
  have hU := hu.eventually_mem (hs (mem_singleton _))
  constructor
  · have cd : ContDiffOn ℝ ∞ (quotientY f) U :=
      JointTopology.EvenJet.integralSmooth (F := Y f ∘ k) hu
        (fun z hz => (mem z.1 hz.1 z.2 hz.2).2.comp z hk.contDiffAt)
    exact hU.mono fun _ hp => cd.contDiffAt (hu.mem_nhds hp)
  filter_upwards [hU] with p hp
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => f (p.1,u*p.2)) (p.2 * Y f (p.1,t*p.2)) t := by
    have a : HasDerivAt (fun u => f (p.1,u)) (Y f (p.1,t*p.2)) (t*p.2) :=
      (((mem p hp t ht).1.comp (t*p.2) (f := fun u => (p.1,u))
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    rw [mul_comm]
    simpa [Function.comp_def] using a.comp (h := fun u => u*p.2) t ((hasDerivAt_id' _).mul_const p.2)
  have c : ContinuousOn (fun t => p.2 * Y f (p.1,t*p.2)) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul fun t ht => ((mem p hp t ht).2.continuousAt.comp
      (f := fun u => (p.1,u*p.2)) (by fun_prop)).continuousWithinAt
  unfold quotientY
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (p.1,u*p.2))
      (by rw [uIcc_of_le zero_le_one]; exact d)
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact c))]
  simp

private lemma atY {f : Scalar} {p : Plane} (h : ContDiffAt ℝ ∞ f p) :
    HasDerivAt (fun u => f (p.1,u)) (Y f p) p.2 :=
  ((h.comp p.2 (f := fun t => (p.1,t))
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt

private lemma jetStep {f q : Scalar} {a : ℝ} (hq : SmoothNear q 0)
    (he : ∀ᶠ p : Plane in 𝓝 0, f p = a*q p + p.2 * Y q p) :
    ∀ᶠ p : Plane in 𝓝 0, Y f p = (a+1)*Y q p + p.2 * Y (Y q) p := by
  filter_upwards [hq,smoothY hq,eventually_eventually_nhds.mpr he] with p hp hy he'
  have t : Tendsto (fun u => (p.1,u)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have d := ((atY hp).const_mul a).add ((hasDerivAt_id' p.2).mul (atY hy))
  have e := d.congr_of_eventuallyEq (show (fun u => f (p.1,u)) =ᶠ[𝓝 p.2] _
    from t.eventually he')
  unfold Y at *
  rw [e.deriv]
  ring

private lemma jetStart {f : Scalar} (hf : SmoothNear f 0) :
    ∀ᶠ p : Plane in 𝓝 0, Y f p = 1 * quotientY f p + p.2 * Y (quotientY f) p := by
  obtain ⟨hq,he⟩ := divideY (s := 0) hf
  filter_upwards [hq,eventually_eventually_nhds.mpr he] with p hp he'
  have t : Tendsto (fun u => (p.1,u)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have d := ((hasDerivAt_id' p.2).mul (atY hp)).const_add (f (p.1,0))
  exact (d.congr_of_eventuallyEq (show (fun u => f (p.1,u)) =ᶠ[𝓝 p.2] _
    from t.eventually he')).deriv

lemma quotientJets {f : Scalar} (hf : SmoothNear f 0) :
    quotientY f 0 = Y f 0 ∧ X (quotientY f) 0 = X (Y f) 0 ∧
    2 * Y (quotientY f) 0 = Y (Y f) 0 ∧ 3 * Y (Y (quotientY f)) 0 = Y (Y (Y f)) 0 := by
  have h := jetStart hf
  have q : SmoothNear (quotientY f) 0 := (divideY (s := 0) hf).1
  have h2 := jetStep q h
  have h3 := jetStep (smoothY q) h2
  refine ⟨by simpa using h.self_of_nhds.symm,?_,?_,?_⟩
  · have t : Tendsto (fun u : ℝ => (u,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto _
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [t.eventually h] with u hu
    simpa using hu.symm
  · norm_num at h2
    simpa using h2.self_of_nhds.symm
  · norm_num at h3
    simpa using h3.self_of_nhds.symm

private def axis (f : Scalar) : Scalar := fun p => f (p.2,0)

private lemma axisNear {f : Scalar} (hf : SmoothNear f 0) : SmoothNear (axis f) 0 := by
  have t : Tendsto (fun p : Plane => (p.2,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_snd.prodMk continuous_const).tendsto _
  filter_upwards [t.eventually hf] with z hz
  exact hz.comp z (f := fun p : Plane => (p.2,0)) (by fun_prop)

private lemma axisExpand {f : Scalar} (hf : SmoothNear f 0) :
    ∃ l : ℝ → ℝ, SmoothNear l 0 ∧ l 0 = X f 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), f (x,0) = f 0 + x * l x := by
  obtain ⟨hq,he⟩ := divideY (s := 0) (axisNear hf)
  have t : Tendsto (fun x : ℝ => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  refine ⟨fun x => quotientY (axis f) (0,x),?_, (quotientJets (axisNear hf)).1,t.eventually he⟩
  filter_upwards [t.eventually hq] with z hz
  exact hz.comp z (f := fun x => (0,x)) (by fun_prop)

private lemma axisTwo {f : Scalar} (hf : SmoothNear f 0) :
    ∃ l : ℝ → ℝ, SmoothNear l 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), f (x,0) = f 0 + x * (X f 0 + x * l x) := by
  obtain ⟨l,hl,h0,he⟩ := axisExpand hf
  have t : Tendsto (fun p : Plane => p.2) (𝓝 0) (𝓝 (0:ℝ)) := continuous_snd.tendsto _
  have h : SmoothNear (fun p : Plane => l p.2) 0 := by
    filter_upwards [t.eventually hl] with z hz
    exact hz.comp z contDiffAt_snd
  obtain ⟨hq,eq⟩ := divideY (s := 0) h
  have u : Tendsto (fun x : ℝ => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  refine ⟨fun x => quotientY (fun p => l p.2) (0,x),?_,?_⟩
  · filter_upwards [u.eventually hq] with z hz
    exact hz.comp z (f := fun x => (0,x)) (by fun_prop)
  filter_upwards [u.eventually eq,he] with x hx hh
  rw [hh,← h0]
  exact congrArg (fun z => f 0 + x*z) hx

/-- Repeated smooth division in y, followed by expansion of the coefficients in x.
Every displayed monomial has weight at least four for weights (2,1). -/
theorem weightedExpansion {g : Scalar} (hg : Normal g) :
    ∃ (l m n : ℝ → ℝ) (k : Scalar), SmoothNear l 0 ∧ SmoothNear m 0 ∧
      SmoothNear n 0 ∧ SmoothNear k 0 ∧ ∀ᶠ p : Plane in 𝓝 0,
      rem g p = p.1^2*p.2*l p.1 + p.1*p.2^2*m p.1 +
        p.1*p.2^3*n p.1 + p.2^4*k p := by
  obtain ⟨h,h0,hy,hyy,hxy,hyyy⟩ := hg
  let a := quotientY g
  let b := quotientY a
  let c := quotientY b
  obtain ⟨ha,ea⟩ := divideY (s := 0) h
  obtain ⟨hb,eb⟩ := divideY (s := 0) ha
  obtain ⟨hc,ec⟩ := divideY (s := 0) hb
  obtain ⟨hd,ed⟩ := divideY (s := 0) hc
  obtain ⟨a0,ax,ay,ayy⟩ := quotientJets h
  obtain ⟨b0,_,by',_⟩ := quotientJets ha
  have e0 : b 0 = 0 := b0.trans (by linarith)
  have e1 : c 0 = 1 := (quotientJets hb).1.trans (by linarith)
  obtain ⟨l,hl,el⟩ := axisTwo ha
  obtain ⟨m,hm,_,em⟩ := axisExpand hb
  obtain ⟨n,hn,_,en⟩ := axisExpand hc
  refine ⟨l,m,n,quotientY c,hl,hm,hn,hd,?_⟩
  have t : Tendsto (fun p : Plane => p.1) (𝓝 0) (𝓝 (0:ℝ)) := continuous_fst.tendsto _
  filter_upwards [ea,eb,ec,ed,t.eventually el,t.eventually em,t.eventually en]
    with p h₁ h₂ h₃ h₄ l₁ m₁ n₁
  change quotientY (quotientY g) 0 = 0 at e0
  change quotientY (quotientY (quotientY g)) 0 = 1 at e1
  unfold rem model
  rw [h₁,h0,h₂,h₃,h₄,l₁,m₁,n₁,a0,hy,ax,hxy,e0,e1]
  unfold c b a
  ring

theorem weightedCurve {g y : Scalar} (hg : Normal g)
    (hy : ∀ s ∈ Icc (0:ℝ) 1, SmoothNear y (s,0) ∧ ∀ᶠ t in 𝓝 s, y (t,0) = 0) :
    ∃ q : Scalar, ∀ s ∈ Icc (0:ℝ) 1, SmoothNear q (s,0) ∧
      ∀ᶠ p in 𝓝 (s,(0:ℝ)), rem g (-3*p.2^2,y p) = p.2^4 * q p := by
  obtain ⟨l,m,n,k,hl,hm,hn,hk,he⟩ := weightedExpansion hg
  let x : Scalar := fun p => -3*p.2^2
  let u := quotientY y
  refine ⟨fun p => 9*p.2*u p*l (x p) - 3*u p^2*m (x p) -
    3*p.2*u p^3*n (x p) + u p^4*k (x p,y p), fun s hs => ?_⟩
  obtain ⟨h,h0⟩ := hy s hs
  obtain ⟨hu,eu⟩ := divideY h
  have hx : ContDiff ℝ ∞ x := by unfold x; fun_prop
  have tx : Tendsto x (𝓝 (s,0)) (𝓝 0) := by simpa [x] using hx.continuous.tendsto (s,0)
  have ty := h.self_of_nhds.continuousAt.tendsto
  rw [h0.self_of_nhds] at ty
  have tk : Tendsto (fun p => (x p,y p)) (𝓝 (s,0)) (𝓝 0) := tx.prodMk_nhds ty
  constructor
  · filter_upwards [h,hu,tx.eventually hl,tx.eventually hm,tx.eventually hn,tk.eventually hk]
      with p hY hU hL hM hN hK
    have L := hL.comp p hx.contDiffAt
    have M := hM.comp p hx.contDiffAt
    have N := hN.comp p hx.contDiffAt
    have K := hK.comp p (hx.contDiffAt.prodMk hY)
    exact ((((contDiffAt_const.mul contDiffAt_snd).mul hU).mul L).sub
      ((contDiffAt_const.mul (hU.pow 2)).mul M) |>.sub
      (((contDiffAt_const.mul contDiffAt_snd).mul (hU.pow 3)).mul N)).add
      ((hU.pow 4).mul K)
  · filter_upwards [tk.eventually he,eu,(continuous_fst.tendsto (s,(0:ℝ))).eventually h0]
      with p hp hq hz
    change rem g (x p,y p) = _
    rw [hp]
    simp only [hq,hz,zero_add,x,u]
    ring

section CompactInverse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local inverses at fixed points with identity derivative agree after restricting
to a common injectivity neighborhood of the compact set. -/
theorem uniformInverse {K : Set E} {f : E → E} (hc : IsCompact K)
    (fix : ∀ z ∈ K, f z = z) (hs : ∀ z ∈ K, SmoothNear f z)
    (hd : ∀ z ∈ K, HasFDerivAt f (ContinuousLinearMap.id ℝ E) z) :
    ∃ u : E → E, ∀ z ∈ K, SmoothNear u z ∧ u z = z ∧
      HasFDerivAt u (ContinuousLinearMap.id ℝ E) z ∧
      (∀ᶠ p in 𝓝 z, u (f p) = p) ∧ ∀ᶠ p in 𝓝 z, f (u p) = p := by
  have hinj : InjOn f K := fun x hx y hy h => (fix x hx).symm.trans (h.trans (fix y hy))
  let I := ContinuousLinearEquiv.refl ℝ E
  have strict (z : E) (hz : z ∈ K) :
      HasStrictFDerivAt f (I : E →L[ℝ] E) z :=
    (hs z hz).self_of_nhds.hasStrictFDerivAt' (hd z hz) (by simp)
  obtain ⟨U,hU,hi⟩ := hinj.exists_mem_nhdsSet hc
    (fun z hz => (hs z hz).self_of_nhds.continuousAt) (by
      intro z hz
      let e := (strict z hz).toOpenPartialHomeomorph f
      exact ⟨e.source,e.open_source.mem_nhds (strict z hz).mem_toOpenPartialHomeomorph_source,
        e.injOn⟩)
  let u := Function.invFunOn f U
  refine ⟨u,fun z hz => ?_⟩
  have hl : ∀ᶠ p in 𝓝 z, u (f p) = p :=
    (eventually_mem_set.mpr (mem_nhdsSet_iff_forall.mp hU z hz)).mono
      fun _ hp => hi.leftInvOn_invFunOn hp
  have hu : u z = z := by simpa [fix z hz] using hl.self_of_nhds
  have d : HasFDerivAt u (ContinuousLinearMap.id ℝ E) z := by
    have h := ((strict z hz).to_local_left_inverse hl).hasFDerivAt
    rw [fix z hz] at h
    exact h
  have hr : ∀ᶠ p in 𝓝 z, f (u p) = p := by
    have h := (strict z hz).eventually_right_inverse
    have e := (strict z hz).localInverse_unique hl
    rw [fix z hz] at h e
    filter_upwards [h,e] with p hp ep
    rwa [ep]
  refine ⟨?_,hu,d,hl,hr⟩
  have t := d.continuousAt.tendsto
  rw [hu] at t
  have hD : ∀ᶠ x in 𝓝 z, ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = fderiv ℝ f x := by
    refine ((hs z hz).self_of_nhds.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (t := range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) ?_
    rw [(hd z hz).fderiv]
    exact I.nhds
  filter_upwards [t.eventually hD,t.eventually (hs z hz),hr,
    t.eventually (eventually_eventually_nhds.mpr hl)] with p hb hf hp he
  obtain ⟨B,hB⟩ := hb
  have df : HasFDerivAt f (B : E →L[ℝ] E) (u p) := by
    rw [hB]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have H : ContDiffAt ℝ ∞ u (f (u p)) :=
    (hf.to_localInverse df (by simp)).congr_of_eventuallyEq
      ((hf.hasStrictFDerivAt' df (by simp)).localInverse_unique he)
  rwa [hp] at H
end CompactInverse

lemma pathY {g : Scalar} {p : Plane} (hg : ContDiffAt ℝ ∞ g p) (s : ℝ) :
    Y (path g s) p = (p.1+3*p.2^2) + s * (Y g p - (p.1+3*p.2^2)) := by
  have m : HasDerivAt (fun t => model (p.1,t)) (p.1+3*p.2^2) p.2 := by
    simpa [model,Pi.pow_def,Pi.add_def] using
      (((hasDerivAt_id' p.2).const_mul p.1).add ((hasDerivAt_id' p.2).pow 3))
  exact (m.add (((atY hg).sub m).const_mul s)).deriv

def crit (g : Scalar) (p : Space) := Y (path g p.1) p.2

theorem criticalFactors {g : Scalar} (hg : Normal g) :
    ∃ U V : Space → ℝ, ∀ s : ℝ, SmoothNear U (s,0) ∧ SmoothNear V (s,0) ∧
      U (s,0) = 1 ∧ V (s,0) = 1 ∧
      ∀ᶠ p : Space in 𝓝 (s,0), crit g p = p.2.1 * U p + 3*p.2.2^2 * V p := by
  obtain ⟨h,_,hy,hyy,hxy,hyyy⟩ := hg
  have f := smoothY h
  obtain ⟨ha,ea⟩ := divideY (s := 0) f
  obtain ⟨hb,eb⟩ := divideY (s := 0) ha
  obtain ⟨a0,_,ay,_⟩ := quotientJets f
  have b0 : quotientY (quotientY (Y g)) 0 = 3 := (quotientJets ha).1.trans (by linarith)
  obtain ⟨l,hl,l0,el⟩ := axisExpand f
  obtain ⟨m,hm,_,em⟩ := axisExpand ha
  refine ⟨fun p => 1+p.1*(l p.2.1 + p.2.2*m p.2.1-1),
    fun p => 1+p.1*(quotientY (quotientY (Y g)) p.2/3-1),fun s => ?_⟩
  have tx : Tendsto (fun p : Space => p.2.1) (𝓝 (s,0)) (𝓝 0) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have t : Tendsto (fun p : Space => p.2) (𝓝 (s,0)) (𝓝 0) := continuous_snd.tendsto _
  refine ⟨?_,?_,by simp [l0,hxy],by norm_num [b0],?_⟩
  · filter_upwards [tx.eventually hl,tx.eventually hm] with p hL hM
    exact contDiffAt_const.add (contDiffAt_fst.mul
      (((hL.comp p contDiffAt_snd.fst).add
        (contDiffAt_snd.snd.mul (hM.comp p contDiffAt_snd.fst))).sub contDiffAt_const))
  · filter_upwards [t.eventually hb] with p hp
    exact contDiffAt_const.add (contDiffAt_fst.mul
      (((hp.comp p contDiffAt_snd).div_const 3).sub contDiffAt_const))
  · filter_upwards [t.eventually h,t.eventually ea,t.eventually eb,
      tx.eventually el,tx.eventually em] with p hp e₁ e₂ e₃ e₄
    unfold crit
    rw [pathY hp,e₁,e₂,e₃,e₄,hy,a0,hyy]
    ring

def chart (g : Scalar) (p : Space) : Space := (p.1,crit g p,p.2.2)
def insert (p : Plane) : Space := (p.1,0,p.2)
def base (p : Space) : Plane := (p.1,p.2.2)

lemma chartJet {g : Scalar} (hg : Normal g) (s : ℝ) :
    SmoothNear (chart g) (s,0) ∧ chart g (s,0) = (s,0) ∧
    HasFDerivAt (chart g) (ContinuousLinearMap.id ℝ Space) (s,0) := by
  obtain ⟨U,V,h⟩ := criticalFactors hg
  obtain ⟨hu,hv,u0,v0,he⟩ := h s
  let x : Space → ℝ := fun p => p.2.1
  let y : Space → ℝ := fun p => p.2.2
  let f : Space → ℝ := fun p => x p * U p + (3*y p)*y p * V p
  have eq : crit g =ᶠ[𝓝 (s,0)] f := by
    filter_upwards [he] with p hp
    simp only [f,x,y,hp,pow_two,mul_assoc]
  have hx : ContDiff ℝ ∞ x := by unfold x; fun_prop
  have hy : ContDiff ℝ ∞ y := by unfold y; fun_prop
  have dx := (hx.differentiable (by simp) (s,0)).hasFDerivAt
  have dy := (hy.differentiable (by simp) (s,0)).hasFDerivAt
  have du := (hu.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have dv := (hv.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have df : HasFDerivAt f (fderiv ℝ x (s,0)) (s,0) := by
    simpa [show x (s,0) = 0 from rfl,show y (s,0) = 0 from rfl,u0,Pi.mul_def,
      Pi.add_def,f] using (dx.mul du).add ((((hasFDerivAt_const (𝕜 := ℝ) (3:ℝ) (s,(0:Plane))).mul dy).mul dy).mul dv)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hu,hv,eq.eventuallyEq_nhds] with p hU hV e
    have hf : ContDiffAt ℝ ∞ f p := (hx.contDiffAt.mul hU).add
      (((contDiffAt_const.mul hy.contDiffAt).mul hy.contDiffAt).mul hV)
    exact contDiffAt_fst.prodMk ((hf.congr_of_eventuallyEq e).prodMk hy.contDiffAt)
  · simp [chart,eq.self_of_nhds,f,x,y]
  · have ds := (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt (x := (s,(0:Plane)))
    have d := ds.prodMk ((df.congr_of_eventuallyEq eq).prodMk dy)
    have i : HasFDerivAt id _ (s,(0:Plane)) := ds.prodMk (dx.prodMk dy)
    rw [← i.unique (hasFDerivAt_id _)]
    exact d

def graph (a : Scalar) (p : Plane) := -3*p.2^2*a p

/-- Solve for x using the inverse chart. The ratio of the two smooth factors
of the critical equation gives the quadratic coefficient on the graph. -/
theorem criticalGraph {g : Scalar} (hg : Normal g) :
    ∃ a : Scalar, ∀ s ∈ Icc (0:ℝ) 1, SmoothNear a (s,0) ∧ a (s,0) = 1 ∧
      ∀ᶠ p : Space in 𝓝 (s,0), crit g p = 0 ↔ p.2.1 = graph a (base p) := by
  obtain ⟨U,V,h⟩ := criticalFactors hg
  obtain ⟨u,hu⟩ := uniformInverse (f := chart g)
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_singleton (x := (0:Plane))))
    (by rintro ⟨s,z⟩ ⟨_,hz⟩; change z = 0 at hz; subst z; exact (chartJet hg s).2.1)
    (by rintro ⟨s,z⟩ ⟨_,hz⟩; change z = 0 at hz; subst z; exact (chartJet hg s).1)
    (by rintro ⟨s,z⟩ ⟨_,hz⟩; change z = 0 at hz; subst z; exact (chartJet hg s).2.2)
  let k := u ∘ insert
  let a : Scalar := fun p => V (k p) / U (k p)
  refine ⟨a,fun s hs => ?_⟩
  obtain ⟨su,u0,_,hl,hr⟩ := hu (s,0) ⟨hs,rfl⟩
  obtain ⟨hU,hV,U0,V0,he⟩ := h s
  have ci : ContDiff ℝ ∞ insert := by unfold insert; fun_prop
  have ti : Tendsto insert (𝓝 (s,0)) (𝓝 (s,0)) := ci.continuous.tendsto _
  have sk : SmoothNear k (s,0) := (ti.eventually su).mono fun p hp => hp.comp p ci.contDiffAt
  have k0 : k (s,0) = (s,0) := u0
  have tk := sk.self_of_nhds.continuousAt.tendsto
  rw [k0] at tk
  have hn := tk.eventually (hU.self_of_nhds.continuousAt.eventually_ne (show U (s,0) ≠ 0 by simp [U0]))
  refine ⟨?_,by simp [a,k0,U0,V0],?_⟩
  · filter_upwards [sk,tk.eventually hV,tk.eventually hU,hn] with p hp hv hu hne
    exact (hv.comp p hp).div (hu.comp p hp) hne
  have aux : ∀ᶠ p in 𝓝 (s,(0:ℝ)), k p = (p.1,graph a p,p.2) ∧ crit g (k p) = 0 := by
    filter_upwards [ti.eventually hr,tk.eventually he,hn] with p hp e hne
    change chart g (k p) = insert p at hp
    obtain ⟨e₁,e₂,e₃⟩ := (show (k p).1 = p.1 ∧ crit g (k p) = 0 ∧ (k p).2.2 = p.2 by
      simpa [chart,insert,Prod.ext_iff] using hp)
    refine ⟨Prod.ext e₁ (Prod.ext ?_ e₃),e₂⟩
    rw [e₂,e₃] at e
    change (k p).2.1 = -3*p.2^2*(V (k p)/U (k p))
    field_simp
    linarith
  have tb : Tendsto base (𝓝 (s,0)) (𝓝 (s,0)) :=
    (show Continuous base by unfold base; fun_prop).tendsto _
  filter_upwards [tb.eventually aux,hl] with p hp hlp
  constructor
  · intro e
    have eq : chart g p = insert (base p) := by simp [chart,insert,base,e]
    rw [eq] at hlp
    change k (base p) = p at hlp
    exact congrArg (fun z : Space => z.2.1) (hlp.symm.trans hp.1)
  · intro e
    have eq : p = k (base p) := by rw [hp.1]; exact Prod.ext rfl (Prod.ext e rfl)
    exact (congrArg (crit g) eq).trans hp.2

def param (a : Scalar) : Scalar := fun p => p.2 * √(a p)
def reparam (a : Scalar) (p : Plane) : Plane := (p.1,param a p)

lemma paramJet {a : Scalar} {s : ℝ} (ha : SmoothNear a (s,0)) (h0 : a (s,0) = 1) :
    SmoothNear (reparam a) (s,0) ∧ reparam a (s,0) = (s,0) ∧
    HasFDerivAt (reparam a) (ContinuousLinearMap.id ℝ Plane) (s,0) := by
  have h : SmoothNear (fun p => √(a p)) (s,0) := by
    filter_upwards [ha,ha.self_of_nhds.continuousAt.eventually_ne (show a (s,0) ≠ 0 by simp [h0])]
      with p hp hn
    exact hp.sqrt hn
  refine ⟨h.mono (fun _ hp => contDiffAt_fst.prodMk (contDiffAt_snd.mul hp)),
    by simp [reparam,param],?_⟩
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (s,0))
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (s,0))
  have d := dy.mul (h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  simp only [show (ContinuousLinearMap.snd ℝ ℝ ℝ) (s,0) = 0 from rfl,zero_smul,h0,Real.sqrt_one,one_smul,zero_add] at d
  exact dx.prodMk d

theorem curveExists {g : Scalar} (hg : Normal g) :
    ∃ v y : Scalar, Curve g v y ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ t in 𝓝 s, y (t,0) = 0 := by
  obtain ⟨a,ha⟩ := criticalGraph hg
  have jets (p : Plane) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ {(0:ℝ)}) :
      SmoothNear (reparam a) p ∧ reparam a p = p ∧
      HasFDerivAt (reparam a) (ContinuousLinearMap.id ℝ Plane) p := by
    rcases p with ⟨s,t⟩
    obtain ⟨hs,ht⟩ := hp
    change t = 0 at ht
    subst t
    exact paramJet (ha s hs).1 (ha s hs).2.1
  obtain ⟨u,hu⟩ := uniformInverse (f := reparam a)
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_singleton (x := (0:ℝ))))
    (fun p hp => (jets p hp).2.1) (fun p hp => (jets p hp).1) (fun p hp => (jets p hp).2.2)
  let y : Scalar := fun p => (u p).2
  refine ⟨param a,y,?_,?_⟩
  · intro s hs
    obtain ⟨su,u0,du,hl,hr⟩ := hu (s,0) ⟨hs,rfl⟩
    obtain ⟨sa,a0,he⟩ := ha s hs
    have sy : SmoothNear y (s,0) := su.mono fun _ hp => hp.snd
    refine ⟨(paramJet sa a0).1.mono (fun _ hp => hp.snd),sy,by simp [param],
      congrArg Prod.snd u0,?_,?_,?_⟩
    · rw [yeq sy.self_of_nhds]
      change fderiv ℝ (fun x => (u x).2) (s,0) (0,1) = 1
      rw [du.snd.fderiv]
      rfl
    · filter_upwards [hl,hr] with p h₁ h₂
      have eq : (u p).1 = p.1 := by exact (congrArg Prod.fst h₂ : (reparam a (u p)).1 = p.1)
      have e : param a (u p) = p.2 := congrArg Prod.snd h₂
      refine ⟨?_,congrArg Prod.snd h₁⟩
      exact (congrArg (param a) (show (p.1,y p) = u p from Prod.ext eq.symm rfl)).trans e
    · have tb : Tendsto base (𝓝 (s,0)) (𝓝 (s,0)) :=
        (show Continuous base by unfold base; fun_prop).tendsto _
      have pos := sa.self_of_nhds.continuousAt.eventually (Ioi_mem_nhds (show 0 < a (s,0) by simp [a0]))
      filter_upwards [he,tb.eventually pos] with p hp hpos
      change crit g p = 0 ↔ p.2.1 = -3 * param a (base p)^2
      rw [hp]
      simp only [graph,param,mul_pow,Real.sq_sqrt (le_of_lt hpos),mul_assoc]
  · intro s hs
    have hl := (hu (s,0) ⟨hs,rfl⟩).2.2.2.1
    have t : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 s) (𝓝 (s,0)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [t.eventually hl] with x hx
    simpa [y,reparam,param] using congrArg Prod.snd hx

section Integration
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Set Space}

private def avg (F : Space × ℝ → E) (p : Space) := ∫ t in (0:ℝ)..1, F (p,t)
private def spatial (F : Space × ℝ → E) (z : Space × ℝ) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ Space ℝ)

private lemma avgSmooth (F : Space × ℝ → E) (ho : IsOpen D)
    (h : ∀ p ∈ D, ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F (p,t)) :
    ContDiffOn ℝ ∞ (avg F) D := by
  suffices ∀ n : ℕ, ContDiffOn ℝ n (avg F) D from contDiffOn_infty.mpr this
  intro n
  induction n generalizing E with
  | _ =>
    have hd (p) (hp : p ∈ D) (t) (ht : t ∈ Icc (0:ℝ) 1) :
        ContDiffAt ℝ ∞ (spatial F) (p,t) :=
      ((h p hp t ht).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
    have der (p) (hp : p ∈ D) : HasFDerivAt (avg F) (avg (spatial F) p) p := by
      obtain ⟨r,hr,hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
      let J := Icc (0:ℝ) 1
      have cj : IsCompact J := isCompact_Icc
      obtain ⟨C,hC⟩ := ((isCompact_closedBall p r).prod cj).exists_bound_of_continuousOn
        (f := spatial F) fun z hz =>
          (hd _ (hrD hz.1) _ hz.2).continuousAt.continuousWithinAt
      have ae : ∀ᵐ t ∂volume.restrict (Ι (0:ℝ) 1), t ∈ J := by
        rw [uIoc_of_le zero_le_one]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
      have cf (q) (hq : q ∈ D) : ContinuousOn (fun t => F (q,t)) J :=
        fun t ht => ((h q hq t ht).continuousAt.comp
          (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
      have cd : ContinuousOn (fun t => spatial F (p,t)) J :=
        fun t ht => ((hd p hp t ht).continuousAt.comp
          (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
        (F := fun q t => F (q,t)) (F' := fun q t => spatial F (q,t)) (bound := fun _ => C)
        (Metric.closedBall_mem_nhds p hr) ?_ ?_ ?_
        (ae.mono fun t ht q hq => hC (q,t) ⟨hq,ht⟩) intervalIntegrable_const ?_
      · filter_upwards [ho.eventually_mem hp] with q hq
        rw [uIoc_of_le zero_le_one]
        exact ((cf q hq).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le zero_le_one]
        exact cf p hp
      · rw [uIoc_of_le zero_le_one]
        exact (cd.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · exact ae.mono fun t ht q hq =>
          ((h q (hrD hq) t ht).differentiableAt (by simp)).hasFDerivAt.comp q
            (hasFDerivAt_prodMk_left q t)
    first
    | rw [Nat.cast_zero,contDiffOn_zero]
      exact fun p hp => (der p hp).continuousAt.continuousWithinAt
    | rename_i m ih _ _
      rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ho.uniqueDiffOn]
      exact ⟨by simp,_,ih _ hd,fun p hp => (der p hp).hasFDerivWithinAt⟩
end Integration

def foot (b : Scalar) (p : Space) : Space := (p.1,b (base p),p.2.2)
def seg (b : Scalar) (z : Space × ℝ) : Space :=
  (z.1.1,b (base z.1) + z.2*(z.1.2.1-b (base z.1)),z.1.2.2)

def DX (f : Space → ℝ) (p : Space) := fderiv ℝ f p (0,1,0)
def divX (b : Scalar) (f : Space → ℝ) := avg (DX f ∘ seg b)

/-- Hadamard division along horizontal segments starting on the graph x = b(s,y). -/
lemma divideGraph {b : Scalar} {s : ℝ} (hb : SmoothNear b (s,0)) (b0 : b (s,0) = 0)
    {f : Space → ℝ} (hf : SmoothNear f (s,0)) :
    SmoothNear (divX b f) (s,0) ∧ divX b f (s,0) = DX f (s,0) ∧
    ∀ᶠ p : Space in 𝓝 (s,0), f p - f (foot b p) = (p.2.1-b (base p))*divX b f p := by
  let W := interior {p | ContDiffAt ℝ ∞ f p}
  let D := interior {p | ContDiffAt ℝ ∞ b (base p)}
  have tb : Tendsto base (𝓝 (s,0)) (𝓝 (s,0)) :=
    (show Continuous base by unfold base; fun_prop).tendsto _
  have hD : (s,(0:Plane)) ∈ D := mem_interior_iff_mem_nhds.mpr (tb.eventually hb)
  have hW : (s,(0:Plane)) ∈ W := mem_interior_iff_mem_nhds.mpr hf
  have sc (z : Space × ℝ) (hz : z.1 ∈ D) : ContDiffAt ℝ ∞ (seg b) z := by
    have h : ContDiffAt ℝ ∞ b (base z.1) := interior_subset hz
    have hc := h.comp z (f := fun w : Space × ℝ => base w.1) (by unfold base; fun_prop)
    exact contDiffAt_fst.fst.prodMk
      ((hc.add (contDiffAt_snd.mul (contDiffAt_fst.snd.fst.sub hc))).prodMk contDiffAt_fst.snd.snd)
  have sz (t : ℝ) : seg b ((s,0),t) = (s,0) := by simp [seg,base,b0]
  have hsub : {(s,(0:Plane))} ×ˢ Icc (0:ℝ) 1 ⊆ interior (seg b ⁻¹' W) := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    change p = (s,0) at hp
    subst p
    exact mem_interior_iff_mem_nhds.mpr ((sc _ hD).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (show seg b ((s,0),t) ∈ W by rwa [sz])))
  obtain ⟨U,V,hu,_,hs,hv,hm⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior hsub
  have sf (p) (hp : p ∈ U) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ f (seg b (p,t)) := by
    have h : (p,t) ∈ interior (seg b ⁻¹' W) := hm ⟨hp,hv ht⟩
    have hw : (p,t) ∈ seg b ⁻¹' W := interior_subset h
    exact interior_subset (show seg b (p,t) ∈ W from hw)
  have sd (p) (hp : p ∈ U ∩ D) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ (DX f ∘ seg b) (p,t) :=
    (((sf p hp.1 t ht).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0,1,0) : Space)))).comp _ (sc _ hp.2)
  have op : IsOpen (U ∩ D) := hu.inter isOpen_interior
  have ev := op.eventually_mem (show (s,(0:Plane)) ∈ U ∩ D from ⟨hs rfl,hD⟩)
  refine ⟨ev.mono (fun _ hp => (avgSmooth _ op sd).contDiffAt (op.mem_nhds hp)),?_,?_⟩
  · simp [divX,avg,sz]
  filter_upwards [ev] with p hp
  let d := p.2.1-b (base p)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => f (seg b (p,u))) (d * DX f (seg b (p,t))) t := by
    have e : HasDerivAt (fun u => seg b (p,u)) (0,d,0) t := by
      have m : HasDerivAt (fun u => b (base p)+u*d) d t := by
        simpa using ((hasDerivAt_id' t).mul_const d).const_add (b (base p))
      exact (hasDerivAt_const t p.1).prodMk (m.prodMk (hasDerivAt_const t p.2.2))
    have eq : d * DX f (seg b (p,t)) = fderiv ℝ f (seg b (p,t)) (0,d,0) := by
      unfold DX
      rw [← smul_eq_mul,← map_smul]
      simp
    rw [eq]
    exact ((sf p hp.1 t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun u => seg b (p,u)) t e
  have hc : ContinuousOn (fun t => d * DX f (seg b (p,t))) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul fun t ht => ((sd p hp t ht).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  unfold divX avg
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (seg b (p,u)))
      (by rw [uIcc_of_le zero_le_one]; exact hd)
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hc))]
  simp [seg,foot]

def tang (g : Scalar) (p : Space) := X (path g p.1) p.2
def num (g A B : Scalar) (p : Space) :=
  rem g p.2 - (A (p.1,p.2.1) + B (p.1,p.2.1)*tang g p)

lemma tangSmooth {g : Scalar} (hg : Normal g) (s : ℝ) : SmoothNear (tang g) (s,0) := by
  have t : Tendsto (fun p : Space => p.2) (𝓝 (s,0)) (𝓝 0) := continuous_snd.tendsto _
  let w : Space → ℝ := fun p => p.2.2 + p.1 * (X g p.2 - p.2.2)
  have he : tang g =ᶠ[𝓝 (s,0)] w := (t.eventually hg.1).mono fun _ hp => pathX hp _
  filter_upwards [he.eventuallyEq_nhds,t.eventually (smoothX hg.1)] with p hp hx
  have hw : ContDiffAt ℝ ∞ w p := contDiffAt_snd.snd.add
    (contDiffAt_fst.mul ((hx.comp p contDiffAt_snd).sub contDiffAt_snd.snd))
  exact hw.congr_of_eventuallyEq hp

lemma critJet {g : Scalar} (hg : Normal g) (s : ℝ) :
    SmoothNear (crit g) (s,0) ∧ DX (crit g) (s,0) = 1 := by
  obtain ⟨h,_,d⟩ := chartJet hg s
  refine ⟨h.mono (fun _ hp => hp.snd.fst),?_⟩
  have hd : HasFDerivAt (crit g) _ (s,0) := d.snd.fst
  unfold DX
  rw [hd.fderiv]
  rfl

lemma numJet {g A B : Scalar} {s : ℝ} (hg : Normal g)
    (ha : SmoothNear A (s,0)) (hb : SmoothNear B (s,0))
    (za : doubleZero A s) (zb : doubleZero B s) :
    SmoothNear (num g A B) (s,0) ∧ DX (num g A B) (s,0) = 0 := by
  have t : Tendsto (fun p : Space => p.2) (𝓝 (s,0)) (𝓝 0) := continuous_snd.tendsto _
  have u : Tendsto (fun p : Space => (p.1,p.2.1)) (𝓝 (s,0)) (𝓝 (s,0)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have ht := tangSmooth hg s
  have hn : SmoothNear (num g A B) (s,0) := by
    filter_upwards [t.eventually hg.1,u.eventually ha,u.eventually hb,ht] with p hp hA hB hw
    have r : ContDiffAt ℝ ∞ (rem g) p.2 := hp.sub (show ContDiffAt ℝ ∞ model p.2 by
      unfold model; fun_prop)
    have c : ContDiffAt ℝ ∞ (fun z : Space => (z.1,z.2.1)) p := by fun_prop
    exact (r.comp p contDiffAt_snd).sub ((hA.comp p c).add ((hB.comp p c).mul hw))
  refine ⟨hn,?_⟩
  let line := fun x : ℝ => (s,x,(0:ℝ))
  have dl : HasDerivAt line (0,1,0) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have dn := (hn.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := line) 0 dl
  have dt := (ht.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := line) 0 dl
  have d := (hasDerivAt_const (0:ℝ) (0:ℝ)).sub ((along ha).add ((along hb).mul dt))
  rw [za.2,zb.2,zb.1,zero_mul,zero_mul,add_zero,add_zero,sub_zero] at d
  have d0 : HasDerivAt (num g A B ∘ line) 0 0 := by
    apply d.congr_of_eventuallyEq
    filter_upwards with x
    simp [line,num,rem,model,hg.2.1]
  exact dn.unique d0

def rootX (v : Scalar) : Scalar := fun p => -3 * v p ^ 2

lemma identityOfRestrictions {g v y we wo re ro : Scalar} (hg : Normal g)
    (hc : Curve g v y) (hr : Restrictions g y we wo re ro) :
    ∃ C, Identity g (coeffA re ro we wo) (coeffB ro wo) C := by
  let A := coeffA re ro we wo
  let B := coeffB ro wo
  let b := rootX v
  let N := num g A B
  let D := crit g
  refine ⟨fun p => divX b N p / divX b D p,fun s hs => ?_⟩
  obtain ⟨ha,hb,za,zb,eq⟩ := coefficients hr s hs
  obtain ⟨hv,_,v0,_,_,inv,curve⟩ := hc s hs
  have sb : SmoothNear b (s,0) := hv.mono fun _ h => contDiffAt_const.mul (h.pow 2)
  have b0 : b (s,0) = 0 := by simp [b,rootX,v0]
  have tb : Tendsto base (𝓝 (s,0)) (𝓝 (s,0)) :=
    (show Continuous base by unfold base; fun_prop).tendsto _
  have tf : Tendsto (foot b) (𝓝 (s,0)) (𝓝 (s,0)) := by
    have t := sb.self_of_nhds.continuousAt.tendsto.comp tb
    rw [b0] at t
    exact (continuous_fst.tendsto (s,(0:Plane))).prodMk_nhds
      (t.prodMk_nhds ((continuous_snd.comp continuous_snd).tendsto (s,(0:Plane))))
  have hd : ∀ᶠ p in 𝓝 (s,(0:Plane)), D (foot b p) = 0 :=
    (tf.eventually curve).mono fun _ h => h.mpr rfl
  have tv : Tendsto (fun p : Plane => (p.1,v p)) (𝓝 (s,0)) (𝓝 (s,0)) := by
    have t := hv.self_of_nhds.continuousAt.tendsto
    rw [v0] at t
    exact (continuous_fst.tendsto _).prodMk_nhds t
  have hn : ∀ᶠ p in 𝓝 (s,(0:Plane)), N (foot b p) = 0 := by
    filter_upwards [tb.eventually (tv.eventually eq),tb.eventually inv] with p e hi
    change rem g (b (base p),y ((base p).1,v (base p))) =
      A (p.1,b (base p)) + B (p.1,b (base p)) *
        X (path g p.1) (b (base p),y ((base p).1,v (base p))) at e
    rw [hi.2] at e
    exact sub_eq_zero.mpr e
  obtain ⟨sn,n0⟩ := numJet hg ha hb za zb
  obtain ⟨sd,d0⟩ := critJet hg s
  obtain ⟨sN,eN,hN⟩ := divideGraph sb b0 sn
  obtain ⟨sD,eD,hD⟩ := divideGraph sb b0 sd
  have nz : divX b D (s,0) ≠ 0 := by rw [show divX b D (s,0) = 1 from eD.trans d0]; norm_num
  have ev := sD.self_of_nhds.continuousAt.eventually_ne nz
  refine ⟨ha,hb,?_,za,zb,div_eq_zero_iff.mpr (.inl (eN.trans n0)),?_⟩
  · filter_upwards [sN,sD,ev] with p hp hq hne
    exact hp.div hq hne
  · filter_upwards [ev,hN,hD,hn,hd] with p hne hp hq h₁ h₂
    change N p - N (foot b p) = _ * divX b N p at hp
    change D p - D (foot b p) = _ * divX b D p at hq
    rw [h₁,sub_zero] at hp
    rw [h₂,sub_zero] at hq
    have e : N p = divX b N p / divX b D p * D p := by
      rw [hp,hq]
      change divX b D p ≠ 0 at hne
      field_simp
    exact (sub_eq_iff_eq_add'.mp e)

theorem division : Contracts.division := by
  intro g hg
  obtain ⟨v,y,hc,hz⟩ := curveExists hg
  obtain ⟨q,hq⟩ := weightedCurve hg (y := y) (fun s hs => ⟨(hc s hs).2.1,hz s hs⟩)
  obtain ⟨we,wo,re,ro,hr⟩ := restrictionsOfFactor (curveXJet hg hc) hq
  obtain ⟨C,hC⟩ := identityOfRestrictions hg hc hr
  exact ⟨v,y,we,wo,re,ro,_,_,C,hc,hr,hC⟩

end
end JointTopology.SurfaceGerm.Cusp
