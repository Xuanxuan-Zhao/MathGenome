import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SmoothMax
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped ContDiff Topology
open Filter Set Real
namespace FourVolumes.AN05
open private traceH Hess leviTrace secondRay traceCriterion from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
namespace SmoothMax

private def P (x : ℝ) := ∫ t in (0 : ℝ)..x, smoothTransition t
private def chi (x : ℝ) := 1 + (P x + P (-x)) - (P 1 + P (-1))
private def H (x : ℝ) := smoothTransition x - smoothTransition (-x)

private lemma dP (x : ℝ) : HasDerivAt P (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable _ _)
    (smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    smoothTransition.continuousAt

private lemma dchi (x : ℝ) : HasDerivAt chi (H x) x := by
  simpa only [H, mul_neg, mul_one, sub_eq_add_neg] using!
    (((dP x).add ((dP (-x)).comp x (hasDerivAt_id' x).neg)).const_add 1).sub_const
      (P 1 + P (-1))

private lemma Hsmooth : ContDiff ℝ ∞ H := by
  unfold H
  fun_prop

private lemma cs : ContDiff ℝ ∞ chi := by
  rw [contDiff_infty_iff_deriv, show deriv chi = H from funext fun x => (dchi x).deriv]
  exact ⟨fun x => (dchi x).differentiableAt, Hsmooth⟩

private lemma hm : Monotone H :=
  fun _ _ h => sub_le_sub (smoothTransition.monotone h) (smoothTransition.monotone (neg_le_neg h))

private lemma cv : ConvexOn ℝ univ chi := by
  apply Monotone.convexOn_univ_of_deriv (cs.differentiable (by simp))
  rw [show deriv chi = H from funext fun x => (dchi x).deriv]
  exact hm

private lemma support (x y : ℝ) : chi x + H x * (y - x) ≤ chi y := by
  rcases lt_trichotomy x y with h|rfl|h
  · have e := cv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h (dchi x)
    rw [slope_def_field] at e
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp e]
  · simp
  · have e := cv.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h (dchi x)
    rw [slope_def_field] at e
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp e]

private lemma hb (x : ℝ) : -1 ≤ H x ∧ H x ≤ 1 := by
  unfold H
  constructor <;> linarith [smoothTransition.nonneg x, smoothTransition.nonneg (-x),
    smoothTransition.le_one x, smoothTransition.le_one (-x)]

private lemma low (x : ℝ) : |x| ≤ chi x := by
  have a : chi 1 = 1 := by unfold chi; ring
  have b : chi (-1) = 1 := by unfold chi; rw [neg_neg]; ring
  have c : H 1 = 1 := by simp [H, smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  have d : H (-1) = -1 := by simp [H, smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  have l := support 1 x
  have r := support (-1) x
  rw [a,c] at l
  rw [b,d] at r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hx (x : ℝ) : H x * x ≤ |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; nlinarith [(hb x).2]
  · rw [abs_of_nonpos h]; nlinarith [(hb x).1]

private lemma high (x : ℝ) : chi x ≤ |x| + 1 := by
  have a : chi 1 = 1 := by unfold chi; ring
  have b : H 0 = 0 := by simp [H]
  have t := support 0 1
  rw [a,b] at t
  linarith [support x 0, hx x]

private lemma outside (x : ℝ) (h : 1 ≤ |x|) : chi x = |x| := by
  have a : chi 1 = 1 := by unfold chi; ring
  have b : chi (-1) = 1 := by unfold chi; rw [neg_neg]; ring
  apply le_antisymm _ (low x)
  rcases le_total 0 x with h'|h'
  · rw [abs_of_nonneg h'] at *
    nlinarith [support x 1, (hb x).2]
  · rw [abs_of_nonpos h'] at *
    nlinarith [support x (-1), (hb x).1]

private def M (d : ℝ) (p : ℝ × ℝ) :=
  (p.1 + p.2 + d * chi ((p.1 - p.2) / d)) / 2

private lemma ms (d : ℝ) : ContDiff ℝ ∞ (M d) := by
  unfold M
  have := cs
  fun_prop

private lemma plane {d e : ℝ} (hd : 0 < d) (he : 0 < e) (h : d ≤ e)
    (p q : ℝ × ℝ) :
    M d p + (1 + H ((p.1-p.2)/d)) / 2 * (q.1-p.1) +
      (1 - H ((p.1-p.2)/d)) / 2 * (q.2-p.2) ≤ M e q := by
  let x := (p.1-p.2)/d
  let y := (q.1-q.2)/e
  have a : d*x = p.1-p.2 := mul_div_cancel₀ _ hd.ne'
  have b : e*y = q.1-q.2 := mul_div_cancel₀ _ he.ne'
  have c := mul_le_mul_of_nonneg_left (support x y) he.le
  have f := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ((hx x).trans (low x)))
  unfold M
  linarith only [c,f,congrArg (fun z => H x * z) a,congrArg (fun z => H x * z) b]

private lemma mc {d : ℝ} (hd : 0 < d) : ConvexOn ℝ univ (M d) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  have h := cv.2 (mem_univ ((p.1-p.2)/d)) (mem_univ ((q.1-q.2)/d)) ha hb hab
  simp only [M, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  rw [show (a*p.1+b*q.1-(a*p.2+b*q.2))/d = a*((p.1-p.2)/d)+b*((q.1-q.2)/d) by ring]
  linarith only [mul_le_mul_of_nonneg_left h hd.le]

private lemma mm {d : ℝ} (hd : 0 < d) : Monotone (M d) := by
  intro p q h
  obtain ⟨l,r⟩ := hb ((p.1-p.2)/d)
  refine le_trans ?_ (plane hd hd le_rfl p q)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by linarith) (sub_nonneg.mpr h.1)))
    (mul_nonneg (by linarith) (sub_nonneg.mpr h.2))

private lemma bounds {d : ℝ} (hd : 0 < d) (s t : ℝ) :
    (d ≤ |s-t| → M d (s,t) = max s t) ∧
    max s t ≤ M d (s,t) ∧ M d (s,t) ≤ max s t + d/2 := by
  have e : 2 * max s t = s+t+|s-t| := by
    rcases le_total t s with h|h
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have a : d * |(s-t)/d| = |s-t| := by
    rw [abs_div,abs_of_pos hd,mul_div_cancel₀ _ hd.ne']
  simp only [M]
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [outside _ (by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).mpr h)]
    linarith
  · linarith [mul_le_mul_of_nonneg_left (low ((s-t)/d)) hd.le]
  · linarith [mul_le_mul_of_nonneg_left (high ((s-t)/d)) hd.le]

private lemma ray {d : ℝ} (hd : 0 < d) {a b : ℝ → ℝ}
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) :
    (1 + H ((a 0-b 0)/d))/2 * deriv (deriv a) 0 +
    (1 - H ((a 0-b 0)/d))/2 * deriv (deriv b) 0 ≤
      deriv (deriv (fun t => M d (a t,b t))) 0 := by
  let u := fun t => (a t-b t)/d
  have eq : deriv (fun t => M d (a t,b t)) =ᶠ[𝓝 0]
      fun t => (deriv a t + deriv b t + d * (H (u t) * ((deriv a t-deriv b t)/d)))/2 := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with t ht hs
    have da := (ht.differentiableAt (by decide)).hasDerivAt
    have db := (hs.differentiableAt (by decide)).hasDerivAt
    exact (((da.add db).add (((dchi (u t)).comp t
      ((da.sub db).div_const d)).const_mul d)).div_const 2).deriv
  have da := ((ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)).hasDerivAt
  have db := ((hb.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)).hasDerivAt
  have du := (((ha.differentiableAt (by decide)).hasDerivAt.sub
    (hb.differentiableAt (by decide)).hasDerivAt).div_const d)
  have dh := ((Hsmooth.differentiable (by simp) (u 0)).hasDerivAt.comp 0 du)
  have e := (((da.add db).add ((dh.mul ((da.sub db).div_const d)).const_mul d)).div_const 2).deriv
  rw [eq.deriv_eq]
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, u] at e ⊢
  rw [e]
  have hn : 0 ≤ deriv H ((a 0-b 0)/d) := hm.deriv_nonneg
  field_simp
  nlinarith [mul_nonneg hn (sq_nonneg (deriv a 0 - deriv b 0))]

variable {n : ℕ} {D : Set (Cn n)} {a b : Cn n → ℝ} {z : Cn n}

private lemma hessBound {d : ℝ} (hd : 0 < d)
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z) (v : Cn n) :
    (1 + H ((a z-b z)/d))/2 * Hess a z v v +
    (1 - H ((a z-b z)/d))/2 * Hess b z v v ≤
      Hess (fun w => M d (a w,b w)) z v v := by
  have hc : ContDiffAt ℝ 2 (fun w => M d (a w,b w)) z :=
    ((ms d).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.comp z (ha.prodMk hb)
  let p := fun t : ℝ => z + t • v
  have hp : ContDiffAt ℝ 2 p 0 := by unfold p; fun_prop
  have e : p 0 = z := by simp [p]
  have ha' : ContDiffAt ℝ 2 a (p 0) := e.symm ▸ ha
  have hb' : ContDiffAt ℝ 2 b (p 0) := e.symm ▸ hb
  unfold Hess
  rw [secondRay ha, secondRay hb, secondRay hc]
  simpa only [Function.comp_apply, e] using!
    ray hd (ha'.comp 0 hp) (hb'.comp 0 hp)

private lemma traceBound {d : ℝ} (hd : 0 < d)
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z) (v : Cn n) :
    min (traceH a z v) (traceH b z v) ≤ traceH (fun w => M d (a w,b w)) z v := by
  let x := (a z-b z)/d
  obtain ⟨l,r⟩ := SmoothMax.hb x
  have h : (1 + H x)/2 * traceH a z v + (1 - H x)/2 * traceH b z v ≤
      traceH (fun w => M d (a w,b w)) z v := by
    unfold traceH
    linarith only [hessBound hd ha hb v, hessBound hd ha hb (Complex.I • v)]
  apply le_trans _ h
  rcases le_total (traceH a z v) (traceH b z v) with h'|h'
  · rw [min_eq_left h']
    nlinarith
  · rw [min_eq_right h']
    nlinarith

private lemma posTrace (ho : IsOpen D) (ha : ContDiffOn ℝ 2 a D)
    (hs : IsStrictlyPlurisubharmonicOn D (fun z => (a z : EReal)))
    (hz : z ∈ D) (v : Cn n) (hv : v ≠ 0) : 0 < traceH a z v := by
  have h := ((strictLevi ho ha).mp hs z hz v hv).2
  rw [leviTrace (ha.contDiffAt (ho.mem_nhds hz))] at h
  norm_num at h
  linarith

end SmoothMax

open SmoothMax in
theorem smoothMax : Specs.smoothMax := by
  refine ⟨M, fun d hd => ⟨ms d, mc hd, mm hd, bounds hd, ?_⟩, ?_⟩
  · intro n D a b ha hb pa pb
    let c := fun z => M d (a z,b z)
    have hc : ContDiffOn ℝ ∞ c D :=
      (ms d).comp_contDiffOn (ha.prodMk hb)
    have ho := pa.1
    have ha2 : ContDiffOn ℝ 2 a D := ha.of_le (by simp)
    have hb2 : ContDiffOn ℝ 2 b D := hb.of_le (by simp)
    have hc2 : ContDiffOn ℝ 2 c D := hc.of_le (by simp)
    have h (z) (hz : z ∈ D) (v) : min (traceH a z v) (traceH b z v) ≤ traceH c z v :=
      traceBound hd (ha2.contDiffAt (ho.mem_nhds hz)) (hb2.contDiffAt (ho.mem_nhds hz)) v
    refine ⟨hc, (traceCriterion ho hc2).mpr ?_, fun sa sb => (strictLevi ho hc2).mpr ?_⟩
    · intro z hz v hv
      exact le_trans (le_min ((traceCriterion ho ha2).mp pa z hz v hv)
        ((traceCriterion ho hb2).mp pb z hz v hv)) (h z hz v)
    · intro z hz v hv
      have ht : 0 < traceH c z v := lt_of_lt_of_le
        (lt_min (posTrace ho ha2 sa hz v hv) (posTrace ho hb2 sb hz v hv)) (h z hz v)
      rw [leviTrace (hc2.contDiffAt (ho.mem_nhds hz))]
      simp [ht]
  · intro s t
    constructor
    · intro d hd e he h
      simpa using plane (show 0 < d from hd) (show 0 < e from he) h (s,t) (s,t)
    · have ht : Tendsto (fun d : ℝ => max s t + d/2) (𝓝[>] 0) (𝓝 (max s t)) := by
        simpa using (tendsto_const_nhds (x := max s t)).add
          ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).div_const 2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (eventually_mem_nhdsWithin.mono fun _ hd => (bounds hd s t).2.1)
        (eventually_mem_nhdsWithin.mono fun _ hd => (bounds hd s t).2.2)

end FourVolumes.AN05
