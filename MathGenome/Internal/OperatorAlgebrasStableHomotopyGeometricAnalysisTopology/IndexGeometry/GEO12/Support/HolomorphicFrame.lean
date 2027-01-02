import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HolomorphicFrame
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Module

noncomputable section
open Filter Topology Metric MeasureTheory Complex BoundedContinuousFunction
open scoped ContDiff Matrix.Norms.Operator Real
namespace IndexGeometry.GEO12.Support.HolomorphicFrame

/- Differentiate the translation orbit in the supremum norm. Compact support
ensures uniform continuity of each derivative, including at the cutoff. -/
section Shift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shift (f : ℂ →ᵇ E) (x : ℂ) : ℂ →ᵇ E :=
  f.compContinuous ⟨fun y => y + x, by fun_prop⟩

def bundle (f : ℂ → E) (hc : Continuous f) (hk : HasCompactSupport f) : ℂ →ᵇ E :=
  let h := (hk.isCompact_range hc).exists_bound_of_continuousOn
    (f := id) continuousOn_id
  ofNormedAddCommGroup f hc h.choose fun x => h.choose_spec _ ⟨x,rfl⟩

def point (g : ℂ →ᵇ (ℂ →L[ℝ] E)) : ℂ →L[ℝ] (ℂ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ContinuousLinearMap.compLeftContinuousBounded ℂ
        (ContinuousLinearMap.apply ℝ E v) g
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp only [ContinuousLinearMap.compLeftContinuousBounded_apply, ContinuousLinearMap.apply_apply, map_smul, RingHom.id_apply, _root_.smul_apply, BoundedContinuousFunction.smul_apply] }
    ‖g‖ fun v => (BoundedContinuousFunction.norm_le (by positivity)).2 fun x =>
      ((g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg v))

def pointL : (ℂ →ᵇ (ℂ →L[ℝ] E)) →L[ℝ] ℂ →L[ℝ] (ℂ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := point
      map_add' := by intros; ext; simp [point]
      map_smul' := by intros; ext; simp [point] }
    1 fun g => by
      rw [one_mul]
      exact (point g).opNorm_le_bound (norm_nonneg g) fun v =>
        (BoundedContinuousFunction.norm_le (by positivity)).2 fun x =>
          ((g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg v))

theorem shift_deriv (f : ℂ →ᵇ E) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (x : ℂ) : HasFDerivAt (shift f)
    (pointL (shift (bundle _ (hf.continuous_fderiv (by simp)) (hk.fderiv ℝ)) x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    ((hk.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv (by simp))) c hc
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with h hh
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro y
  have H := (convex_ball (y+x) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun t _ => hf.differentiable (by simp) t)
    (fun t ht => show ‖fderiv ℝ f t - fderiv ℝ f (y+x)‖ ≤ c by
      simpa only [dist_eq_norm] using (hu (show dist t (y+x) < δ from ht)).le)
    (mem_ball_self hδ) (show y+x+h ∈ ball (y+x) δ by simpa [mem_ball] using hh)
  rw [add_sub_cancel_left, add_assoc] at H
  exact H

theorem shift_smooth (f : ℂ →ᵇ E) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ContDiff ℝ ∞ (shift f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ (shift f) from fun x =>
      (shift_deriv f hf hk x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (shift_deriv f hf hk x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (shift f) = _ from funext fun x => (shift_deriv f hf hk x).fderiv]
    let g := bundle _ (hf.continuous_fderiv (by simp)) (hk.fderiv ℝ)
    exact pointL.contDiff.comp (ih g (show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)) (show HasCompactSupport (fderiv ℝ f) from hk.fderiv ℝ))
end Shift

open intervalIntegral
section Kernel
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def dir (t : ℝ) := Complex.exp (t * I)

@[simp] theorem dir_norm (t : ℝ) : ‖dir t‖ = 1 := by simp [dir, Complex.norm_exp]

def ray (f : ℂ →ᵇ E) (z : ℂ) (r t : ℝ) := dir (-t) • f (z + r • dir t)

def avg (f : ℂ →ᵇ E) (z : ℂ) (r : ℝ) := ∫ t in 0..2*π, ray f z r t

omit [CompleteSpace E] in
theorem avg_cont (f : ℂ →ᵇ E) : Continuous (Function.uncurry (avg f)) := by
  apply continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℂ × ℝ => ray f p.1 p.2) _ continuous_const
  unfold Function.uncurry ray dir
  fun_prop

omit [CompleteSpace E] in
theorem avg_int (f : ℂ →ᵇ E) (z : ℂ) (b : ℝ) :
    IntervalIntegrable (avg f z) volume 0 b :=
  ((avg_cont f).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

def raw (b : ℝ) (f : ℂ →ᵇ E) (z : ℂ) := ∫ r in 0..b, avg f z r

omit [CompleteSpace E] in
theorem raw_bound (b : ℝ) (f : ℂ →ᵇ E) (z : ℂ) :
    ‖raw b f z‖ ≤ (2*π*|b|)*‖f‖ := by
  have hb : ∀ r : ℝ, ‖avg f z r‖ ≤ ‖f‖ * |2*π - 0| := by
    intro r
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    simpa [ray, norm_smul] using f.norm_coe_le_norm (z + r • dir t)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hb r)).trans ?_
  rw [sub_zero, sub_zero, abs_of_pos (by positivity : 0 < 2*π)]
  exact le_of_eq (by ring)

/-- Unnormalized polar Cauchy integral. The area factor cancels the radial
    denominator. For positive b this integrates f(z+w)/w over the disk of radius b. -/
def polar (b : ℝ) : (ℂ →ᵇ E) →L[ℂ] (ℂ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ofNormedAddCommGroup (raw b f)
        (continuous_parametric_intervalIntegral_of_continuous (avg_cont f) continuous_const)
        _ (raw_bound b f)
      map_add' := by
        intro f g
        ext z
        change raw b (f+g) z = raw b f z + raw b g z
        unfold raw
        rw [← intervalIntegral.integral_add (avg_int f z b) (avg_int g z b)]
        congr 1
        funext r
        unfold avg
        rw [← intervalIntegral.integral_add]
        · simp [ray, smul_add]
        all_goals apply Continuous.intervalIntegrable; unfold ray dir; fun_prop
      map_smul' := by
        intro c f
        ext z
        change raw b (c • f) z = c • raw b f z
        unfold raw avg
        simp only [← intervalIntegral.integral_smul, ray, BoundedContinuousFunction.smul_apply,
          smul_comm (dir _) c] }
    (2*π*|b|) fun f => (BoundedContinuousFunction.norm_le (by positivity)).2 (raw_bound b f)

theorem polar_bound (b : ℝ) (f : ℂ →ᵇ E) :
    ‖polar b f‖ ≤ (2*π*|b|)*‖f‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).2 (raw_bound b f)

theorem polar_shift (b : ℝ) (f : ℂ →ᵇ E) (x : ℂ) :
    shift (polar b f) x = polar b (shift f x) := by
  ext z
  change raw b f (z+x) = raw b (shift f x) z
  simp only [raw, avg, ray, shift, compContinuous_apply, ContinuousMap.coe_mk, add_right_comm z x]
end Kernel
section Inversion
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E]

theorem dir_deriv (t : ℝ) : HasDerivAt dir (dir t * I) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using! ofRealCLM.hasDerivAt (x := t)
  simpa [dir] using! (h.mul_const I).cexp

omit [CompleteSpace E] in
theorem decomp (L : ℂ →L[ℝ] E) (t : ℝ) :
    dir (-t) • (L 1 + I • L I) = L (dir t) + I • L (dir t * I) := by
  have h (x : ℂ) : L x = (x.re : ℂ) • L 1 + (x.im : ℂ) • L I := by
    rw [Complex.coe_smul, Complex.coe_smul, ← map_smul, ← map_smul, ← map_add,
      Complex.real_smul, Complex.real_smul, mul_one, re_add_im]
  have e : dir (-t) = ((dir t).re : ℂ) - ((dir t).im : ℂ) * I := by
    unfold dir
    rw [Complex.exp_mul_I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp [sub_eq_add_neg]
  rw [h (dir t), h (dir t * I), mul_I_re, mul_I_im, ofReal_neg, e]
  rw [smul_add, ← mul_smul, sub_mul, mul_assoc _ I I, I_mul_I]
  module

theorem angle_zero (f : ℂ → E) (hf : ContDiff ℝ ∞ f) (z : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (∫ t in 0..2*π, fderiv ℝ f (z + r • dir t) (dir t * I)) = 0 := by
  apply (smul_right_injective E hr)
  dsimp only
  rw [smul_zero, ← intervalIntegral.integral_smul]
  have d (t : ℝ) : HasDerivAt (fun t => f (z + r • dir t))
      (r • fderiv ℝ f (z + r • dir t) (dir t * I)) t := by
    rw [← map_smul]
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (((dir_deriv t).const_smul r).const_add z)
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => d t)]
  · simp [dir, exp_two_pi_mul_I]
  · have := hf.continuous_fderiv (by simp)
    apply Continuous.intervalIntegrable
    unfold dir
    fun_prop

/-- The angular term vanishes by periodicity. Radial integration leaves
    just the inner endpoint when the boundary data vanish. -/
theorem polar_identity (f : ℂ → E) (hf : ContDiff ℝ ∞ f) (z : ℂ) (b : ℝ)
    (hb : ∀ t, f (z + b • dir t) = 0) :
    (∫ r in 0..b, ∫ t in 0..2*π, dir (-t) •
      (fderiv ℝ f (z+r • dir t) 1 + I • fderiv ℝ f (z+r • dir t) I)) =
      (2*π : ℝ) • (-f z) := by
  have hc := hf.continuous_fderiv (by simp)
  let F := fun (r t : ℝ) => fderiv ℝ f (z+r • dir t) (dir t)
  have hF : Continuous (Function.uncurry F) := by unfold Function.uncurry F dir; fun_prop
  have h : (∫ r in 0..b, ∫ t in 0..2*π, F r t) = (2*π : ℝ) • (-f z) := by
    rw [intervalIntegral_intervalIntegral_swap (F := F)]
    · have hh (t : ℝ) : (∫ r in 0..b, F r t) = -f z := by
        have d (r : ℝ) : HasDerivAt (fun r => f (z + r • dir t)) (F r t) r := by
          have h' : HasDerivAt (fun r : ℝ => z + r • dir t) (dir t) r := by
            simpa using! (((hasDerivAt_id' r).smul_const (dir t)).const_add z)
          exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h'
        rw [integral_eq_sub_of_hasDerivAt (fun r _ => d r)]
        · rw [hb, zero_smul, add_zero, zero_sub]
        · apply Continuous.intervalIntegrable; unfold F dir; fun_prop
      simp only [hh, intervalIntegral.integral_const, sub_zero]
    · exact (hF.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_) h
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with r hr _
  simp_rw [decomp]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_smul, angle_zero f hf z r hr,
    smul_zero, add_zero]
  all_goals apply Continuous.intervalIntegrable; unfold dir; fun_prop

theorem polar_pde (f : ℂ →ᵇ E) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (z : ℂ) (b : ℝ) (hb : ∀ t, f (z + b • dir t) = 0) :
    fderiv ℝ (⇑(polar b f)) z 1 + I • fderiv ℝ (⇑(polar b f)) z I =
    (2*π : ℝ) • (-f z) := by
  let L : (ℂ →ᵇ E) →L[ℂ] E := (evalCLM ℂ (0 : ℂ)).comp (polar b)
  have eq : (⇑(polar b f)) = (L.restrictScalars ℝ) ∘ shift f := by
    funext x
    change polar b f x = polar b (shift f x) 0
    rw [← polar_shift]
    change _ = polar b f (0+x)
    rw [zero_add]
  have d := ((L.restrictScalars ℝ).hasFDerivAt.comp z (shift_deriv f hf hk z)).fderiv
  rw [← eq] at d
  let g := pointL (shift (bundle _ (hf.continuous_fderiv (by simp)) (hk.fderiv ℝ)) z)
  rw [d]
  change L (g 1) + I • L (g I) = _
  rw [← map_smul, ← map_add]
  change raw b (g 1 + I • g I) 0 = _
  have gg (v x : ℂ) : g v x = fderiv ℝ f (x+z) v := rfl
  simp only [raw, avg, ray, zero_add, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply, gg, add_comm _ z]
  exact polar_identity f hf z b hb
end Inversion
section Solve
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [NormOneClass E]
local notation "B" => ℂ →ᵇ E
local notation "EndB" => (ℂ →ᵇ E) →L[ℝ] (ℂ →ᵇ E)

/-- The translates of the solution are obtained by inverting the corresponding
    translated operators. Smooth inversion gives all orders of regularity. -/
theorem solve (T : EndB) (hT : ∀ f x, shift (T f) x = T (shift f x))
    (A : B) (ha : ContDiff ℝ ∞ A) (hk : HasCompactSupport A)
    (hsmall : ∀ x f, ‖T (shift A x * f)‖ ≤ (1/4 : ℝ) * ‖f‖) :
    ∃ G : B, ContDiff ℝ ∞ G ∧ (∀ z, IsUnit (G z)) ∧ G = 1 + T (A * G) := by
  let S : EndB := T.comp (ContinuousLinearMap.mul ℝ (B) A)
  have bound (x : ℂ) : ‖T.comp (ContinuousLinearMap.mul ℝ (B) (shift A x))‖ < 1 :=
    lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 1/4)
      (hsmall x)) (by norm_num)
  have hzero : shift A 0 = A := by ext; simp [shift]
  have hs : ‖S‖ < 1 := by simpa only [hzero] using bound 0
  have hu : IsUnit (1-S) := (Units.oneSub S hs).isUnit
  let G : B := Ring.inverse (1-S) (1 : B)
  have eq : G = 1 + T (A * G) := by
    have h : (1-S) G = 1 := by
      change ((1-S)*Ring.inverse (1-S)) (1 : B) = _
      rw [Ring.mul_inverse_cancel _ hu]; rfl
    exact sub_eq_iff_eq_add.mp (show G - T (A * G) = 1 from h)
  refine ⟨G, ?_, ?_, eq⟩
  · let U : ℂ → EndB := fun x => 1 - T.comp (ContinuousLinearMap.mul ℝ (B) (shift A x))
    have unit (x : ℂ) : IsUnit (U x) :=
      (Units.oneSub _ (bound x)).isUnit
    have hU : ContDiff ℝ ∞ U := contDiff_const.sub
      (contDiff_const.clm_comp ((ContinuousLinearMap.mul ℝ (B)).contDiff.comp (shift_smooth A ha hk)))
    have hinv : ContDiff ℝ ∞ (fun x => Ring.inverse (U x)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      have h : ContDiffAt ℝ ∞ Ring.inverse (U x) :=
        contDiffAt_ringInverse (R := EndB) ℝ (unit x).unit
      exact h.comp x (hU.contDiffAt)
    have rep : shift G = fun x => Ring.inverse (U x) (1 : B) := by
      funext x
      have h : U x (shift G x) = 1 := by
        change shift G x - T (shift A x * shift G x) = 1
        rw [show shift A x * shift G x = shift (A*G) x from rfl, ← hT]
        change shift (G - T (A*G)) x = _
        rw [sub_eq_iff_eq_add.mpr eq]
        rfl
      calc
        _ = (Ring.inverse (U x) * U x) (shift G x) := by
          rw [Ring.inverse_mul_cancel _ (unit x)]; rfl
        _ = _ := by rw [mul_apply_eq_comp, h]
    have hg : ContDiff ℝ ∞ (shift G) := by rw [rep]; exact hinv.clm_apply contDiff_const
    have e : (⇑G) = (evalCLM ℝ (0:ℂ)) ∘ shift G := by
      funext x
      change G x = G (0+x)
      rw [zero_add]
    rw [e]
    exact (evalCLM ℝ (0:ℂ)).contDiff.comp hg
  · have h1 := hsmall 0 G
    rw [hzero] at h1
    have h2 : ‖G‖ ≤ 1 + ‖T (A * G)‖ := by
      calc
        _ = ‖1 + T (A * G)‖ := congrArg norm eq
        _ ≤ _ := by simpa using norm_add_le (1 : B) (T (A*G))
    intro z
    have h3 : ‖-(T (A * G) z)‖ < 1 := by
      rw [norm_neg]
      exact lt_of_le_of_lt (norm_coe_le_norm _ _) (by linarith)
    have e : G z = 1 - -(T (A*G) z) := by
      rw [sub_neg_eq_add]
      exact congrArg (fun f : B => f z) eq
    rw [e]
    exact (Units.oneSub _ h3).isUnit
end Solve
section Cut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoff (a : ℂ) (R : ℝ) (hR : 0 < R) (A : ℂ → E)
    (ha : ContDiffOn ℝ ∞ A (ball a R)) :
    ∃ (r : ℝ) (B : ℂ →ᵇ E), 0 < r ∧ r < R ∧ ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      (∀ z ∈ ball a r, B z = A z) ∧
      (∀ z ∈ ball a r, ∀ t, B (z + (4*r) • dir t) = 0) ∧
      2*π*|4*r| *‖B‖ ≤ 1/4 := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall a (R/2)).exists_bound_of_continuousOn
    (ha.continuousOn.mono (closedBall_subset_ball (by linarith : R/2 < R)))
  have hM0 := (norm_nonneg _).trans (hM a (mem_closedBall_self (by positivity)))
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*π*|4*r| *M < 1/4 :=
    (show ContinuousWithinAt (fun r : ℝ => 2*π*|4*r| *M) (Set.Ioi 0) 0 from
      (by fun_prop : Continuous (fun r : ℝ => 2*π*|4*r| *M)).continuousWithinAt).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨r, hr, hrR, hs⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).and
    ((eventually_lt_nhds (by positivity : (0:ℝ) < R/4)).filter_mono nhdsWithin_le_nhds |>.and h)).exists
  change 0 < r at hr
  let φ : ContDiffBump a := ⟨r, 2*r, hr, by linarith⟩
  let F : ℂ → E := fun z => φ z • A z
  have hz (z : ℂ) (h : 2*r ≤ dist z a) : F z = 0 := by
    unfold F; rw [φ.zero_of_le_dist h, zero_smul]
  have hd : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hm : z ∈ ball a R
    · exact φ.contDiff.contDiffAt.smul (ha.contDiffAt (isOpen_ball.mem_nhds hm))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      have hh : 2*r < dist z a := by rw [mem_ball] at hm; linarith
      filter_upwards [(continuous_id.dist continuous_const).continuousAt
        (lt_mem_nhds hh)] with y hy
      exact hz y (le_of_lt hy)
  have hk : HasCompactSupport F := φ.hasCompactSupport.smul_right (f' := A)
  let B := bundle F hd.continuous hk
  refine ⟨r,B,hr,by linarith,hd,hk,?_,?_,?_⟩
  · intro z h
    change φ z • A z = _
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall h), one_smul]
  · intro z h t
    apply hz
    have H := dist_triangle (z + (4*r) • dir t) a z
    rw [dist_comm a z, dist_eq_norm (z + _), add_sub_cancel_left, norm_smul, dir_norm,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4*r)] at H
    rw [mem_ball] at h
    linarith
  · have bound : ‖B‖ ≤ M := by
      apply (BoundedContinuousFunction.norm_le hM0).2
      intro z
      change ‖F z‖ ≤ M
      by_cases h : 2*r ≤ dist z a
      · rw [hz z h, norm_zero]; exact hM0
      · unfold F
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans
          (hM z (mem_closedBall.mpr (by linarith)))
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans hs.le
end Cut

set_option maxHeartbeats 800000 in
/-- Local smooth gauge for the Dolbeault operator in C04.06. The coefficient
    absorbs the factor 1/π. We integrate up to 4r so that every outer circle
    centered in the small disk misses the support of the cutoff. -/
theorem localFrame : Specs.IndexGeometry.GEO12.HolomorphicFrame.localFrameType := by
  intro n a R hR A ha
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    refine ⟨R/2, fun _ => 1, by positivity, by linarith, contDiffOn_const, fun z _ =>
      ⟨isUnit_one, ?_⟩⟩
    ext i
    exact isEmptyElim i
  | inr h =>
    let E := Matrix (Fin n) (Fin n) ℂ
    let : NormOneClass E := Matrix.linfty_opNormOneClass
    obtain ⟨r,B,hr,hrR,hd,hk,he,hb,hs⟩ := cutoff a R hR
      (fun z => π⁻¹ • A z) ((contDiffOn_const (c := π⁻¹)).smul ha)
    let T : (ℂ →ᵇ E) →L[ℝ] (ℂ →ᵇ E) := (polar (4*r)).restrictScalars ℝ
    have small (x : ℂ) (f : ℂ →ᵇ E) : ‖T (shift B x * f)‖ ≤ (1/4 : ℝ) * ‖f‖ := by
      have ht : ‖shift B x‖ ≤ ‖B‖ :=
        (BoundedContinuousFunction.norm_le (norm_nonneg B)).2 fun y => B.norm_coe_le_norm (y+x)
      calc
        _ ≤ (2*π*|4*r|) * ‖shift B x * f‖ := polar_bound _ _
        _ ≤ (2*π*|4*r|) * (‖B‖ * ‖f‖) := by
          have := norm_mul_le (shift B x) f
          gcongr
          exact this.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
        _ ≤ _ := by rw [← mul_assoc]; gcongr
    obtain ⟨G,hg,hu,eq⟩ := solve T (polar_shift _) B hd hk small
    refine ⟨r,G,hr,hrR,hg.contDiffOn,fun z hz => ⟨hu z, ?_⟩⟩
    have diff : ContDiff ℝ ∞ (⇑(B * G)) := hd.mul hg
    have supp : HasCompactSupport (⇑(B * G)) := hk.mul_right
    have H := polar_pde (B * G) diff supp z (4*r) (by
      intro t
      rw [BoundedContinuousFunction.mul_apply, hb z hz t, zero_mul])
    have ge : (⇑G) = fun x => 1 + polar (4*r) (B*G) x :=
      congrArg (fun f : ℂ →ᵇ E => (⇑f)) eq
    have de : fderiv ℝ (⇑G) z = fderiv ℝ (⇑(polar (4*r) (B*G))) z := by
      conv => lhs; rw [ge]
      exact fderiv_const_add (𝕜 := ℝ) (f := ⇑(polar (4*r) (B*G))) (1:E)
    rw [de]
    refine Eq.trans (congrArg (fun y : E => (2:ℂ)⁻¹ • y) H) ?_
    erw [BoundedContinuousFunction.mul_apply,he z hz,smul_mul_assoc,← smul_neg,
      smul_smul (2*π : ℝ) π⁻¹, mul_assoc (2:ℝ), mul_inv_cancel₀ Real.pi_ne_zero, mul_one]
    erw [← Complex.coe_smul, ofReal_ofNat, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
end IndexGeometry.GEO12.Support.HolomorphicFrame
