import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RayEstimate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_CUBIC_BOUND
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Set MeasureTheory intervalIntegral Complex
open Specs.JointExpansions.AN15 (rayDir rayIntegral rayWeight)
namespace JointExpansions.AN15
namespace Rays

def Estimate (C : ℝ) : Prop :=
    ∀ {A B : ℝ} {J : Set ℝ} {b : ℝ → ℂ} (ζ L s : ℝ),
    Ioo A B ⊆ J → J ⊆ Icc A B →
    ContDiffOn ℝ 1 b J → BddAbove ((fun x => ‖b x‖) '' J) →
    IntegrableOn (derivWithin b J) J → 1 ≤ L → (s = 1 ∨ s = -1) →
    ‖∫ x in J, exp (I * L * ↑(s * realCubicPhase ζ x)) * b x‖ ≤
      C * L ^ (-1 / 3 : ℝ) * (sSup ((fun x => ‖b x‖) '' J) +
        ∫ x in J, ‖derivWithin b J x‖)

lemma gaussBound {C M h k L : ℝ} (hc : 0 < C) (est : Estimate C)
    (hm : 0 < M) (hh : 0 < h) (hk : 0 ≤ k) (hl : 1 ≤ L)
    (ζ s : ℝ) (hs : s = 1 ∨ s = -1)
    (b : ℝ → ℂ) (hb : ContDiffOn ℝ 1 b (Icc 0 h))
    (bd : ∀ x ∈ Icc 0 h, ‖b x‖ ≤ M ∧ ‖deriv b x‖ ≤ M ∧ DifferentiableAt ℝ b x) :
    ‖∫ x in (0:ℝ)..h, exp (I * L * ↑(s * realCubicPhase ζ x)) *
      (↑(Real.exp (-k*x^2)) * b x)‖ ≤ C * L ^ (-1/3 : ℝ) * (M*(2+h)) := by
  let g := fun x : ℝ => Real.exp (-k*x^2)
  let d := fun x : ℝ => g x * (2*k*x)
  have dg (x : ℝ) : HasDerivAt g (-d x) x := by
    unfold d g
    convert (((hasDerivAt_id' x).pow 2).const_mul (-k)).exp using 1
    simp only [Pi.pow_apply]
    ring
  have gl (x : ℝ) : g x ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have gp (x : ℝ) : 0 < g x := Real.exp_pos _
  let f := fun x => (g x : ℂ) * b x
  have hf : ContDiffOn ℝ 1 f (Icc 0 h) := by
    unfold f g
    exact ContDiffOn.mul ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ 1 g by unfold g; fun_prop)).contDiffOn) hb
  have hd : IntegrableOn (derivWithin f (Icc 0 h)) (Icc 0 h) := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hh) le_rfl).integrableOn_Icc
  have fm : M ∈ upperBounds ((fun x => ‖f x‖) '' Icc 0 h) := by
    rintro _ ⟨x,hx,rfl⟩
    change ‖(g x : ℂ) * b x‖ ≤ M
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (gp x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (gl x) |>.trans (bd x hx).1
  rw [integral_of_le hh.le, ← integral_Icc_eq_integral_Ioc]
  refine (est ζ L s Ioo_subset_Icc_self (Subset.refl _) hf ⟨M,fm⟩ hd hl hs).trans ?_
  have lp : 0 < L := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sup := csSup_le ((nonempty_Icc.mpr hh.le).image _) fm
  let D := fun x => M * (d x + 1)
  have dc : Continuous D := by unfold D d g; fun_prop
  have comp : (∫ x in Icc 0 h, ‖derivWithin f (Icc 0 h) x‖) ≤ ∫ x in Icc 0 h, D x := by
    apply setIntegral_mono_on hd.norm dc.continuousOn.integrableOn_Icc measurableSet_Icc
    intro x hx
    obtain ⟨b1,b2,b3⟩ := bd x hx
    have dn : 0 ≤ d x := mul_nonneg (gp x).le (mul_nonneg (by positivity) hx.1)
    erw [(((dg x).ofReal_comp.mul b3.hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hh x hx) : derivWithin f (Icc 0 h) x = _)]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg dn,
      abs_of_pos (gp x)]
    unfold D
    nlinarith [mul_le_mul_of_nonneg_left b1 dn, mul_le_of_le_one_left
      (norm_nonneg (deriv b x)) (gl x)]
  have val : (∫ x in Icc 0 h, D x) = M * (h - g h) - M * (0 - g 0) := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le hh.le]
    apply integral_eq_sub_of_hasDerivAt (f := fun x => M * (x - g x)) _ (dc.intervalIntegrable _ _)
    intro x _
    convert ((hasDerivAt_id' x).sub (dg x)).const_mul M using 1
    unfold D
    ring
  rw [val, show g 0 = 1 by simp [g]] at comp
  nlinarith [mul_pos hm (gp h)]

lemma disk {ρ x y : ℝ} (hr : 0 < ρ) (hx : 0 ≤ x) (hx' : x ≤ ρ/2)
    (hy : y^2 ≤ 3*ρ^2/4) : ‖(x : ℂ) + y*I‖ ≤ ρ := by
  apply le_of_sq_le_sq _ hr.le
  rw [Complex.sq_norm, normSq_apply]
  simp
  nlinarith

lemma horizontalPhase {ρ z x y u : ℝ} (hu : 0 ≤ u) (hux : u ≤ x)
    (hx : x ≤ ρ/2) (hy : y^2 = 3*ρ^2/4) (hz : -ρ^2/100 ≤ z)
    (he : u*z = u^3) :
    (cubicPhase z (x + y*I)).re ≤ -2*u^3/3 - ρ^2/4*(x-u) := by
  have h1 : x^2 ≤ ρ^2/4 := by nlinarith
  have h2 : u*x ≤ x^2 := by nlinarith
  have h3 : u^2 ≤ x^2 := by nlinarith
  have h4 : (x^2 + u*x + u^2)/3 - y^2 - z ≤ -ρ^2/4 := by nlinarith
  unfold cubicPhase Specs.JointExpansions.AN15.cubicPhase
  rw [pow_succ, sq, div_eq_mul_inv]
  norm_num [Complex.mul_re, Complex.mul_im]
  nlinarith only [he, mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr hux),
    mul_nonneg hu (sq_nonneg y)]

lemma line {R a b : ℝ} {F f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball 0 R))
    (hF : ∀ t ∈ Metric.ball (0:ℂ) R, HasDerivAt F (f t) t)
    (p q : ℂ) (hab : a ≤ b)
    (mem : ∀ x ∈ Icc a b, p + x*q ∈ Metric.ball (0:ℂ) R) :
    (∫ x in a..b, f (p + x*q) * q) = F (p + b*q) - F (p + a*q) := by
  apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (p + x*q))
  · rw [uIcc_of_le hab]
    intro x hx
    simpa [Function.comp_def] using ((hF _ (mem x hx)).comp (x:ℂ)
      (((hasDerivAt_id' (x:ℂ)).mul_const q).const_add p)).comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hf.comp (by fun_prop : ContinuousOn (fun x : ℝ => p + x*q) (Icc a b)) mem).mul
      continuousOn_const

lemma verticalPhase (L z u y s : ℝ) (he : u*z = u^3) (hs : s = 1 ∨ s = -1) :
    exp (L * cubicPhase z (u + y*((s:ℂ)*I))) =
    ↑(Real.exp (L*(-2*u^3/3))) *
      (exp (I * L * ↑((-s) * realCubicPhase (u^2-z) y)) *
       ↑(Real.exp (-(L*u)*y^2))) := by
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← exp_add, ← exp_add]
  congr 1
  unfold cubicPhase Specs.JointExpansions.AN15.cubicPhase realCubicPhase
    Specs.JointExpansions.AN15.realCubicPhase
  have e : (u:ℂ)*z = (u:ℂ)^3 := by exact_mod_cast he
  rcases hs with rfl | rfl <;> push_cast <;>
    ring_nf <;> simp [I_sq, I_pow_three] <;> linear_combination - (L:ℂ) * e

lemma decay {a b M E k : ℝ} (hk : 0 < k) (hm : 0 < M) (he : 0 < E)
    (hab : a ≤ b) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b))
    (bd : ∀ x ∈ Icc a b, ‖f x‖ ≤ M*E*Real.exp (-k*(x-a))) :
    ‖∫ x in a..b, f x‖ ≤ M*E/k := by
  let D := fun x => M*E*Real.exp (-k*(x-a))
  have dc : Continuous D := by unfold D; fun_prop
  have fi := (show ContinuousOn f (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
    (μ := volume)
  have val : (∫ x in a..b, D x) = -D b/k - -D a/k := by
    apply integral_eq_sub_of_hasDerivAt (f := fun x => -D x/k) _ (dc.intervalIntegrable _ _)
    intro x _
    unfold D
    convert (((((hasDerivAt_id' x).sub_const a).const_mul (-k)).exp.const_mul
      (M*E)).neg.div_const k) using 1
    field_simp
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    ((integral_mono_on hab fi.norm (dc.intervalIntegrable _ _) bd).trans ?_)
  rw [val, show D a = M*E by simp [D]]
  have db : 0 < D b := by unfold D; positivity
  field_simp
  linarith

def integrand (a : ℂ × ℂ → ℂ) (L z : ℝ) (t : ℂ) :=
  exp (L * cubicPhase z t) * a (t,z)

lemma vertical {R ρ h M L z u C s : ℝ} {a : ℂ × ℂ → ℂ} {F : ℂ → ℂ}
    (hc : 0 < C) (est : Estimate C) (hm : 0 < M) (hl : 1 ≤ L)
    (hr : 0 < ρ) (hrR : ρ < R) (hh : 0 < h) (heh : h^2 = 3*ρ^2/4)
    (hu : 0 ≤ u) (hu' : u ≤ ρ/2) (he : u*z = u^3)
    (hs : s = 1 ∨ s = -1)
    (ha : ∀ t : ℂ, ‖t‖ ≤ ρ → AnalyticAt ℂ a (t,z) ∧ ‖a (t,z)‖ ≤ M ∧
      ‖fderiv ℂ a (t,z)‖ ≤ M)
    (hf : ContinuousOn (integrand a L z) (Metric.ball 0 R))
    (hF : ∀ t ∈ Metric.ball (0:ℂ) R, HasDerivAt F (integrand a L z t) t) :
    ‖F (u + h*((s:ℂ)*I)) - F u‖ ≤
      C * (M*(2+h)) * Real.exp (L*(-2*u^3/3)) * L ^ (-1/3 : ℝ) := by
  let q := (s:ℂ)*I
  have nq : ‖q‖ = 1 := by rcases hs with rfl|rfl <;> simp [q]
  let p := fun x : ℂ => ((u:ℂ) + x*q,(z:ℂ))
  have mem (x : ℝ) (hx : x ∈ Icc 0 h) : ‖(u:ℂ) + x*q‖ ≤ ρ := by
    rw [show (x:ℂ)*q = ↑(x*s)*I by simp [q,mul_assoc]]
    apply disk hr hu hu'
    rcases hs with rfl|rfl <;> nlinarith [hx.1,hx.2]
  let b := fun x : ℝ => a (p x)
  have hb : ContDiffOn ℝ 1 b (Icc 0 h) := by
    intro x hx
    have h1 : ContDiffAt ℂ 1 a (p x) := (ha _ (mem x hx)).1.contDiffAt
    have h2 : ContDiffAt ℂ 1 p (x:ℂ) := by unfold p; fun_prop
    exact (((h1.comp _ h2).restrict_scalars ℝ).comp x
      (Complex.ofRealCLM.contDiff.contDiffAt)).contDiffWithinAt
  have bd (x : ℝ) (hx : x ∈ Icc 0 h) :
      ‖b x‖ ≤ M ∧ ‖deriv b x‖ ≤ M ∧ DifferentiableAt ℝ b x := by
    obtain ⟨an,bm,dm⟩ := ha _ (mem x hx)
    have dp : HasDerivAt p (q,0) (x:ℂ) := by
      simpa [p] using ((((hasDerivAt_id' (x:ℂ)).mul_const q).const_add (u:ℂ)).prodMk
        (hasDerivAt_const (x:ℂ) (z:ℂ)))
    have db := (an.differentiableAt.hasFDerivAt.comp_hasDerivAt (x:ℂ) dp).comp_ofReal
    refine ⟨bm, ?_, db.differentiableAt⟩
    erw [db.deriv]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa [Prod.norm_def,nq] using dm
  have lp : 0 < L := by linarith
  have g := gaussBound hc est hm hh (mul_nonneg lp.le hu) hl (u^2-z) (-s)
    (by rcases hs with rfl|rfl <;> simp) b hb bd
  let E := Real.exp (L*(-2*u^3/3))
  have ep : 0 < E := Real.exp_pos _
  have eq := line hf hF u q hh.le (fun x hx => by
    simpa [Metric.mem_ball] using (mem x hx).trans_lt hrR)
  simp only [ofReal_zero, zero_mul, add_zero] at eq
  rw [← eq, intervalIntegral.integral_mul_const, norm_mul, nq, mul_one]
  unfold integrand
  simp_rw [show ∀ x : ℝ, exp (L * cubicPhase z (u + x*q)) =
    (E:ℂ) * (exp (I * L * ↑((-s) * realCubicPhase (u^2-z) x)) *
       ↑(Real.exp (-(L*u)*x^2))) from fun x => verticalPhase L z u x s he hs,
    mul_assoc (E:ℂ), mul_assoc (exp _) (↑(Real.exp _) : ℂ)]
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ep]
  exact (mul_le_mul_of_nonneg_left g ep.le).trans (by unfold E; exact le_of_eq (by ring))

lemma horizontal {R ρ M L z u y : ℝ} {a : ℂ × ℂ → ℂ} {F : ℂ → ℂ}
    (hm : 0 < M) (hl : 1 ≤ L) (hr : 0 < ρ) (hrR : ρ < R)
    (hy : y^2 = 3*ρ^2/4) (hz : -ρ^2/100 ≤ z)
    (hu : 0 ≤ u) (hu' : u ≤ ρ/2) (he : u*z = u^3)
    (ha : ∀ t : ℂ, ‖t‖ ≤ ρ → ‖a (t,z)‖ ≤ M)
    (hf : ContinuousOn (integrand a L z) (Metric.ball 0 R))
    (hF : ∀ t ∈ Metric.ball (0:ℂ) R, HasDerivAt F (integrand a L z t) t) :
    ‖F (↑(ρ/2) + y*I) - F (u + y*I)‖ ≤
      (4*M/ρ^2) * Real.exp (L*(-2*u^3/3)) * L ^ (-1/3 : ℝ) := by
  have lp : 0 < L := by linarith
  have mem (x : ℝ) (hx : x ∈ Icc u (ρ/2)) : ‖(x:ℂ) + y*I‖ ≤ ρ :=
    disk hr (hu.trans hx.1) hx.2 hy.le
  have bm (x : ℝ) (hx : x ∈ Icc u (ρ/2)) : (x:ℂ) + y*I ∈ Metric.ball (0:ℂ) R := by
    simpa [Metric.mem_ball] using (mem x hx).trans_lt hrR
  have eq := line hf hF (y*I) 1 hu' (fun x hx => by simpa [add_comm] using bm x hx)
  simp only [mul_one, add_comm ((y:ℂ)*I)] at eq
  rw [← eq]
  let E := Real.exp (L*(-2*u^3/3))
  have ep : 0 < E := Real.exp_pos _
  refine (decay (show 0 < L*(ρ^2/4) by positivity) hm ep hu'
    (hf.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x:ℂ) + y*I) (Icc u (ρ/2))) bm)
    ?_).trans ?_
  · intro x hx
    unfold integrand
    simp only [Function.comp_apply]
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    unfold E
    rw [mul_assoc M, mul_comm M, ← Real.exp_add]
    apply mul_le_mul _ (ha _ (mem x hx)) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (horizontalPhase hu hx.1 hx.2 hy hz he) lp.le]
  · calc
      _ = (4*M/ρ^2)*E*L^(-1:ℝ) := by rw [Real.rpow_neg_one]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl
        (by norm_num)) (by positivity)

end Rays
open Rays

set_option maxHeartbeats 1000000 in
theorem rayEstimate : Specs.JointExpansions.AN15.rayEstimate := by
  intro a R η ρ δ ha hr hrR hd hδ
  obtain ⟨dη,dr⟩ := lt_min_iff.mp hδ
  obtain ⟨C,hc,est⟩ := cubicBound
  let K := Metric.closedBall (0:ℂ) ρ ×ˢ Metric.closedBall (0:ℂ) δ
  have compact : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have an (p : ℂ × ℂ) (hp : p ∈ K) : AnalyticAt ℂ a p :=
    ha p ⟨Metric.closedBall_subset_ball hrR hp.1, Metric.closedBall_subset_ball dη hp.2⟩
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn a K from fun p hp => (an p hp).continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℂ a) K from fun p hp =>
      (an p hp).fderiv.continuousAt.continuousWithinAt)
  let M := max 1 (max B D)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h := ρ * Real.sqrt 3 / 2
  have hh : 0 < h := by unfold h; positivity
  have heh : h^2 = 3*ρ^2/4 := by
    unfold h
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  let A := 4*M/ρ^2 + C * (M*(2+h))
  refine ⟨2*A, by unfold A; positivity, ?_⟩
  intro L z hl hz
  let u := Real.sqrt (max z 0)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = max z 0 := Real.sq_sqrt (le_max_right _ _)
  have hub : u^2 ≤ δ := hu2.le.trans (max_le (le_trans (le_abs_self _) hz) hd.le)
  have hu' : u ≤ ρ/2 := by nlinarith
  have he : u*z = u^3 := by
    rcases le_total z 0 with hz'|hz'
    · simp [u,max_eq_right hz']
    · rw [max_eq_left hz'] at hu2
      linear_combination -u * hu2
  have hz' : -ρ^2/100 ≤ z := by linarith [(abs_le.mp hz).1]
  have zm : (z:ℂ) ∈ Metric.closedBall (0:ℂ) δ := by
    simpa [Metric.mem_closedBall] using hz
  have bd (t : ℂ) (ht : ‖t‖ ≤ ρ) :
      AnalyticAt ℂ a (t,z) ∧ ‖a (t,z)‖ ≤ M ∧ ‖fderiv ℂ a (t,z)‖ ≤ M := by
    have m : (t,(z:ℂ)) ∈ K := ⟨by simpa [Metric.mem_closedBall] using ht, zm⟩
    exact ⟨an _ m, (hB _ m).trans ((le_max_left B D).trans (le_max_right _ _)),
      (hD _ m).trans ((le_max_right B D).trans (le_max_right _ _))⟩
  have diff : DifferentiableOn ℂ (integrand a L z) (Metric.ball 0 R) := by
    intro t ht
    have da := (ha (t,z) ⟨ht, Metric.closedBall_subset_ball dη zm⟩).differentiableAt
    unfold integrand cubicPhase Specs.JointExpansions.AN15.cubicPhase
    exact (DifferentiableAt.mul (by fun_prop)
      (da.comp t (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => (x,(z:ℂ))) t))).differentiableWithinAt
  obtain ⟨F,hF⟩ := diff.isExactOn_ball
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ‖F (ρ * rayDir s) - F u‖ ≤ A * rayWeight L z * L ^ (-1/3 : ℝ) := by
    have hy : (h*s)^2 = 3*ρ^2/4 := by rcases hs with rfl|rfl <;> simpa using heh
    have H := horizontal hm hl hr hrR hy hz' hu hu' he
      (fun t ht => (bd t ht).2.1) diff.continuousOn hF
    have V := vertical hc est hm hl hr hrR hh heh hu hu' he hs bd diff.continuousOn hF
    rw [show (ρ:ℂ)*rayDir s = ↑(ρ/2) + ↑(h*s)*I by unfold rayDir h; push_cast; ring]
    rw [show (h:ℂ)*((s:ℂ)*I) = ↑(h*s)*I by push_cast; ring] at V
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F (u + ↑(h*s)*I)) _).trans
      ((add_le_add H V).trans ?_)
    unfold A rayWeight u
    exact le_of_eq (by ring)
  have ray (s : ℝ) (hs : s = 1 ∨ s = -1) :
      (∫ v in (0:ℝ)..ρ, integrand a L z (v * rayDir s) * rayDir s) =
        F (ρ * rayDir s) - F 0 := by
    have nd : ‖rayDir s‖ = 1 := by
      have e : ‖rayDir s‖^2 = 1 := by
        rw [Complex.sq_norm, normSq_apply]
        rcases hs with rfl|rfl <;> norm_num [rayDir] <;>
          nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      nlinarith [norm_nonneg (rayDir s)]
    have eq := line diff.continuousOn hF 0 (rayDir s) hr.le (by
      intro v hv
      simpa [Metric.mem_ball,norm_mul,nd,abs_of_nonneg hv.1] using hv.2.trans_lt hrR)
    simpa using eq
  change ‖rayIntegral ρ (integrand a L z)‖ ≤ _
  unfold rayIntegral
  rw [ray 1 (.inl rfl), ray (-1) (.inr rfl), sub_sub_sub_cancel_right]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F u) _).trans ?_
  rw [norm_sub_rev (F u)]
  exact (add_le_add (side 1 (.inl rfl)) (side (-1) (.inr rfl))).trans (le_of_eq (by ring))

end JointExpansions.AN15
