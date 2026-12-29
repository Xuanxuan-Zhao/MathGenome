import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.TurningChart
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Topology Metric
namespace JointExpansions.AN15
noncomputable section

private lemma extendLocal {f : ℝ → ℝ} {a : ℝ} {n : ℕ} (h : ContDiffAt ℝ n f a) :
    ∃ g : ℝ → ℝ, ContDiff ℝ n g ∧ f =ᶠ[𝓝 a] g := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (h.eventually (by simp))
  let b : ContDiffBump a := ⟨r/4, r/2, by positivity, by linarith⟩
  refine ⟨fun x => b x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : dist x a < r
    · have hb : ContDiff ℝ n b := b.contDiff (n := n)
      exact hb.contDiffAt.mul (hs (show x ∈ ball a r from hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hl : b.rOut < dist x a := show r/2 < _ by linarith
      filter_upwards [((continuous_id.dist (continuous_const (y := a))).tendsto x).eventually (lt_mem_nhds hl)] with y hy
      simp [b.zero_of_le_dist (x := y) (le_of_lt hy)]
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp [show b y = 1 from hy]

private def avg (a : ℝ) (w f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in (0 : ℝ)..1, w t * f (a + (x-a)*t)

-- Each differentiation introduces one additional factor of t in the weight.
private lemma avgSmooth (a : ℝ) {w f : ℝ → ℝ} (hw : Continuous w) (n : ℕ)
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (avg a w f) := by
  induction n generalizing w f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => w t * f (a + (x-a)*t)) (by
        have := hf.continuous
        unfold Function.uncurry
        fun_prop) 0 1
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hf ⊢
    let F := fun x t => w t * f (a + (x-a)*t)
    let G := fun x t => (w t * t) * deriv f (a + (x-a)*t)
    have hc := hf.1.continuous
    have hd := hf.2.2.continuous
    have H (x : ℝ) : HasDerivAt (avg a w f) (avg a (fun t => w t*t) (deriv f) x) x := by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
        (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
        (f := Function.uncurry G) (by unfold Function.uncurry G; fun_prop)
      have B : IntegrableOn (fun _ : ℝ => C) (Ioc 0 1) volume :=
        continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have D := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := G) (closedBall_mem_nhds x zero_lt_one)
        (Eventually.of_forall fun y => (show Continuous (F y) by unfold F; fun_prop).aestronglyMeasurable)
        ((show Continuous (F x) by unfold F; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (show Continuous (G x) by unfold G; fun_prop).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
            exact hC (y,t) ⟨hy, Ioc_subset_Icc_self ht⟩) B
        (by
          apply Eventually.of_forall
          intro t y _
          have d := ((hf.1 _).hasDerivAt.comp y
            ((((hasDerivAt_id' y).sub_const a).mul_const t).const_add a)).const_mul (w t)
          unfold F G
          convert d using 1 <;> first | rfl | ring)
      unfold avg
      simpa only [avg, intervalIntegral.integral_of_le zero_le_one, F, G] using D.2
    refine ⟨fun x => (H x).differentiableAt, by simp, ?_⟩
    rw [show deriv (avg a w f) = avg a (fun t => w t*t) (deriv f) from
      funext fun x => (H x).deriv]
    exact ih (hw.mul continuous_id) hf.2.2

private lemma segments {a : ℝ} {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 a, p x) :
    ∀ᶠ x in 𝓝 a, ∀ y ∈ uIcc a x, p y := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds a hr] with x hx y hy
  exact hs ((convex_ball a r).ordConnected.uIcc_subset (mem_ball_self hr) hx hy)

private lemma along (a x t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
    a + (x-a)*t ∈ uIcc a x := by
  rw [uIcc_of_le zero_le_one] at ht
  rcases le_total a x with h|h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [ht.1, ht.2]

private lemma avgLocal {a : ℝ} {w f : ℝ → ℝ} (hw : Continuous w)
    (hf : ContDiffAt ℝ 4 f a) : ContDiffAt ℝ 4 (avg a w f) a := by
  obtain ⟨g,hg,he⟩ := extendLocal (n := 4) hf
  apply (avgSmooth a hw 4 hg).contDiffAt.congr_of_eventuallyEq
  filter_upwards [segments he] with x hx
  exact intervalIntegral.integral_congr fun t ht => congrArg (w t * ·) (hx _ (along a x t ht))

private lemma changeVar (f : ℝ → ℝ) (a x : ℝ) :
    (∫ t in a..x, f t) = (x-a) * ∫ t in (0:ℝ)..1, f (a+(x-a)*t) := by
  simpa [smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f (x-a) a).symm


private lemma signAbs (y : ℝ) : Real.sign y * |y| = y := by
  rcases lt_trichotomy y 0 with h|h|h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

private lemma cancelPower (y v : ℝ) (hv : 0 < v) :
    Real.sign y * ((3/2:ℝ) * |y * (Real.sqrt |y| * v)|) ^ (2/3:ℝ) =
    y * ((3/2:ℝ)*v) ^ (2/3:ℝ) := by
  rw [abs_mul, abs_of_nonneg (show 0 ≤ Real.sqrt |y| * v by positivity),
    show (3/2:ℝ) * (|y| * (Real.sqrt |y| * v)) = (|y| * Real.sqrt |y|) * (3/2*v) by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_one_add' (y := 1/2) (abs_nonneg y) (by norm_num), ← Real.rpow_mul (abs_nonneg y),
    show ((1:ℝ)+1/2)*(2/3) = 1 by norm_num, Real.rpow_one, ← mul_assoc, signAbs]

private lemma chartRegular {q : ℝ → ℝ} {a : ℝ} (hq : ContDiff ℝ 5 q)
    (hz : q a = 0) (hp : 0 < deriv q a) :
    ContDiffAt ℝ 4 (turningCoordinate q a) a ∧ 0 < deriv (turningCoordinate q a) a ∧
    ∀ᶠ x in 𝓝 a, Real.sign (x-a) * |q x| = q x := by
  have hd : ContDiff ℝ 4 (deriv q) :=
    (contDiff_succ_iff_deriv (n := 4) |>.mp hq).2.2
  let b := avg a (fun _ => 1) (deriv q)
  have hb : ContDiff ℝ 4 b := avgSmooth a continuous_const 4 hd
  have ba : 0 < b a := by simpa [b, avg] using hp
  have fact (x : ℝ) : q x = (x-a) * b x := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
      (fun y _ => (hq.differentiable (by norm_num) y).hasDerivAt)
      (hd.continuous.intervalIntegrable _ _)
    rw [hz, sub_zero, changeVar] at e
    simpa [b, avg] using e.symm
  have bp : ∀ᶠ x in 𝓝 a, 0 < b x := (hb.continuous.tendsto a).eventually (lt_mem_nhds ba)
  have signq : ∀ᶠ x in 𝓝 a, Real.sign (x-a) * |q x| = q x := by
    filter_upwards [bp] with x hx
    rw [fact, abs_mul, abs_of_pos hx, ← mul_assoc, signAbs]
  suffices ContDiffAt ℝ 4 (turningCoordinate q a) a ∧ 0 < deriv (turningCoordinate q a) a from
    ⟨this.1, this.2, signq⟩
  ·
    let A := avg a Real.sqrt (fun x => Real.sqrt (b x))
    have hA : ContDiffAt ℝ 4 A a := avgLocal Real.continuous_sqrt (hb.contDiffAt.sqrt ba.ne')
    have pa : 0 < A a := by
      apply intervalIntegral.integral_pos zero_lt_one
      · have := hb.continuous
        fun_prop
      · intro t ht; positivity
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using ba⟩
    let V := fun x => ((3/2:ℝ) * A x) ^ (2/3:ℝ)
    have hV : ContDiffAt ℝ 4 V a :=
      (contDiffAt_const.mul hA).rpow_const_of_ne (by change (3/2:ℝ) * A a ≠ 0; positivity)
    have he : turningCoordinate q a =ᶠ[𝓝 a] fun x => (x-a) * V x := by
      filter_upwards [segments bp, hA.continuousAt.eventually (lt_mem_nhds pa)] with x hx px
      have e : (∫ t in a..x, Real.sqrt |q t|) = (x-a) * (Real.sqrt |x-a| * A x) := by
        rw [changeVar]
        unfold A avg
        rw [← intervalIntegral.integral_const_mul (Real.sqrt |x-a|)]
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' := hx _ (along a x t ht)
        rw [uIcc_of_le zero_le_one] at ht
        dsimp only
        rw [fact, add_sub_cancel_left, abs_mul, abs_of_pos ht', abs_mul, abs_of_nonneg ht.1,
          Real.sqrt_mul (mul_nonneg (abs_nonneg (x-a)) ht.1), Real.sqrt_mul (abs_nonneg _), mul_assoc]
      unfold turningCoordinate
      rw [e]
      exact cancelPower _ _ px
    constructor
    · exact ((contDiffAt_id.sub contDiffAt_const).mul hV).congr_of_eventuallyEq he
    · rw [he.deriv_eq]
      change 0 < deriv ((fun x => x-a) * V) a
      rw [(((hasDerivAt_id' a).sub_const a).mul
        (hV.differentiableAt (by norm_num)).hasDerivAt).deriv]
      simp only [sub_self, zero_mul, add_zero, one_mul]
      unfold V
      positivity

-- Cubing keeps the integral squared, so only the locally constant sign needs care.
private lemma cubeChart (q : ℝ → ℝ) (a x : ℝ) :
    turningCoordinate q a x ^ 3 =
      Real.sign (x-a) * (9/4) * (∫ t in a..x, Real.sqrt |q t|)^2 := by
  unfold turningCoordinate
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (2/3:ℝ) * ↑(3:ℕ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast, mul_pow, sq_abs]
  rcases Real.sign_apply_eq (x-a) with h|h|h <;> rw [h] <;> ring

private lemma chartEq {q : ℝ → ℝ} {a x : ℝ} (hq : Continuous q)
    (hx : x ≠ a) (hn : turningCoordinate q a x ≠ 0)
    (hd : DifferentiableAt ℝ (turningCoordinate q a) x)
    (hs : Real.sign (x-a) * |q x| = q x) :
    turningCoordinate q a x * deriv (turningCoordinate q a) x ^ 2 = q x := by
  let z := turningCoordinate q a
  let s := Real.sign (x-a)
  let I := fun y => ∫ t in a..y, Real.sqrt |q t|
  have hI : HasDerivAt I (Real.sqrt |q x|) x := by
    have hc := hq.abs.sqrt
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun y => z y ^ 3) =ᶠ[𝓝 x] fun y => s * (9/4) * I y ^ 2 := by
    rcases hx.lt_or_gt with h|h
    · filter_upwards [gt_mem_nhds h] with y hy
      simp only [z, cubeChart, s, I, Real.sign_of_neg (sub_neg.mpr hy),
        Real.sign_of_neg (sub_neg.mpr h)]
    · filter_upwards [lt_mem_nhds h] with y hy
      simp only [z, cubeChart, s, I, Real.sign_of_pos (sub_pos.mpr hy),
        Real.sign_of_pos (sub_pos.mpr h)]
  have D : z x ^ 2 * deriv z x = s * (3/2) * I x * Real.sqrt |q x| := by
    have d := (hd.hasDerivAt.pow 3).unique
      (((hI.pow 2).const_mul (s * (9/4))).congr_of_eventuallyEq he)
    norm_num at d
    change turningCoordinate q a x ^ 2 * deriv (turningCoordinate q a) x = _
    linarith
  apply mul_left_cancel₀ (pow_ne_zero 3 hn)
  change z x ^ 3 * (z x * deriv z x ^ 2) = z x ^ 3 * q x
  calc
    _ = (z x ^ 2 * deriv z x)^2 := by ring
    _ = s^2 * (9/4) * I x ^ 2 * |q x| := by
      rw [D, mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    _ = (s * (9/4) * I x ^ 2) * (s * |q x|) := by ring
    _ = _ := by rw [show s * |q x| = q x from hs]; exact congrArg (· * q x) (cubeChart q a x).symm

theorem turningChart : TurningChartStatement := by
  intro q a hq hz hp
  obtain ⟨g,hg,eg⟩ := extendLocal (n := 5) hq
  have gz : g a = 0 := eg.eq_of_nhds.symm.trans hz
  have gp : 0 < deriv g a := eg.deriv_eq ▸ hp
  obtain ⟨hc,hd,hs⟩ := chartRegular hg gz gp
  let z := turningCoordinate g a
  have he : turningCoordinate q a =ᶠ[𝓝 a] z := by
    filter_upwards [segments eg] with x hx
    have e : (∫ t in a..x, Real.sqrt |q t|) = ∫ t in a..x, Real.sqrt |g t| :=
      intervalIntegral.integral_congr fun t ht => by simp only [show q t = g t from hx t ht]
    simp only [z, turningCoordinate, e]
  have dc : ContinuousAt (deriv z) a := by
    obtain ⟨f,hf,ef⟩ := extendLocal (n := 4) hc
    exact (hf.continuous_deriv (by norm_num)).continuousAt.congr ef.deriv.symm
  have H : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 4 z x ∧ 0 < deriv z x ∧
      Real.sign (x-a) * |g x| = g x ∧ q x = g x ∧ turningCoordinate q a =ᶠ[𝓝 x] z := by
    filter_upwards [hc.eventually (by norm_num), dc.eventually (lt_mem_nhds hd),
      hs, eg, eventually_eventually_nhds.mpr he] with x h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp H
  rw [Real.closedBall_eq_Icc] at h
  have ha : a ∈ Icc (a-r) (a+r) := ⟨by linarith, by linarith⟩
  have hm : StrictMonoOn z (Icc (a-r) (a+r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (h hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (h (interior_subset hx)).2.1)
  have za : z a = 0 := by simp [z, turningCoordinate]
  refine ⟨a-r,a+r,by linarith,by linarith,he.eq_of_nhds.trans za,?_,?_⟩
  · intro x hx y hy hxy
    rw [(h hx).2.2.2.2.eq_of_nhds, (h hy).2.2.2.2.eq_of_nhds]
    exact hm hx hy hxy
  · intro x hx
    obtain ⟨cx,dx,sx,qx,ex⟩ := h hx
    refine ⟨cx.congr_of_eventuallyEq ex, ?_⟩
    rw [ex.deriv_eq, ex.eq_of_nhds, qx]
    refine ⟨dx, ?_⟩
    by_cases e : x = a
    · simp [e,za,gz]
    have nx : z x ≠ 0 := fun eq => e (hm.injOn hx ha (eq.trans za.symm))
    exact chartEq hg.continuous e nx (cx.differentiableAt (by norm_num)) sx

end
end JointExpansions.AN15
