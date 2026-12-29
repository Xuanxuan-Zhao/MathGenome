import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SphereMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.BallFlux
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C03_PRODUCT_POLYNOMIAL
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 Set Metric Filter
open scoped Topology
namespace JointExpansions.AN16
open private polarInt ballInt stopAt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.BallFlux
variable {n : ℕ} [NeZero n] {A : ℝ}

private def Means (A : ℝ) (f : SchwartzMap (E n) ℂ) : Prop :=
  ∀ (z : E n) (r : ℝ), A + ‖z‖ < r →
    (∫ w : Direction n, f (z + r • w.val) ∂surfaceMeasure n) = 0

private lemma mass (f : SchwartzMap (E n) ℂ) (ha : 0 ≤ A) (h : Means A f)
    (z : E n) (r : ℝ) (hr : A + ‖z‖ < r) :
    (∫ x in ball z r, f x) = ∫ x, f x := by
  have hp := lt_of_le_of_lt (add_nonneg ha (norm_nonneg z)) hr
  rw [ballInt _ f.continuous z hp, ← integral_add_left_eq_self (⇑f) z,
    polarInt _ (f.integrable.comp_add_left z)]
  symm
  apply stopAt hp
  intro t ht
  rw [h z t (hr.trans ht), smul_zero]

private lemma fluxZero (f : SchwartzMap (E n) ℂ) (ha : 0 ≤ A) (h : Means A f)
    (z : E n) (r : ℝ) (hr : A + ‖z‖ < r) (v : E n) :
    (∫ x in ball z r, fderiv ℝ f x v) = 0 := by
  let μ := (volume : Measure (E n)).restrict (ball z r)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, measure_ball_lt_top]⟩
  let F := fun (t : ℝ) (x : E n) => f (t • v + x)
  let D := fun (t : ℝ) (x : E n) => fderiv ℝ f (t • v + x) v
  obtain ⟨C, _, hc⟩ := f.decay 0 1
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at hc
  have hd : Continuous (D 0) := by
    simpa [D] using ((f.smooth 1).continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (bound := fun _ => C * ‖v‖)
    (univ_mem : univ ∈ 𝓝 (0 : ℝ))
    (Eventually.of_forall fun t => (show Continuous (F t) by unfold F; fun_prop).aestronglyMeasurable)
    (by simpa [F, μ, IntegrableOn] using (f.integrable (μ := volume)).integrableOn (s := ball z r))
    hd.aestronglyMeasurable
    (Eventually.of_forall fun x t _ => (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hc (t • v + x)) (norm_nonneg v)))
    (integrable_const _)
    (Eventually.of_forall fun x t _ => by
      have d := ((hasDerivAt_id' t).smul_const v).add_const x
      rw [one_smul] at d
      exact f.differentiableAt.hasFDerivAt.comp_hasDerivAt t d)
  have he : (fun t => ∫ x, F t x ∂μ) =ᶠ[𝓝 0] fun _ => ∫ x, f x := by
    have ht : Continuous (fun t : ℝ => A + ‖t • v + z‖) := by fun_prop
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (show A + ‖(0:ℝ) • v + z‖ < r by simpa))] with t ht'
    rw [← mass f ha h (t • v + z) r ht']
    unfold μ F
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self ((ball (t • v + z) r).indicator (⇑f)) (t • v)]
    simp [indicator, mem_ball]
  simpa [D, μ] using hi.2.unique ((hasDerivAt_const (0:ℝ) (∫ x, f x)).congr_of_eventuallyEq he)

private lemma sphereIntegrable {F : Type} [NormedAddCommGroup F] {g : Direction n → F}
    (hg : Continuous g) : Integrable g (surfaceMeasure n) := by
  have := (PolarVolume.sphere n).1
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma coord (f : SchwartzMap (E n) ℂ) (ha : 0 ≤ A) (h : Means A f) (i : Fin n) :
    Means A (SchwartzMap.smulLeftCLM ℂ (EuclideanSpace.proj i : E n →L[ℝ] ℝ) f) := by
  intro z r hr
  have hp := lt_of_le_of_lt (add_nonneg ha (norm_nonneg z)) hr
  have he := ballFlux f (f.smooth 1) z r hp i
  unfold euclideanVolume at he
  rw [fluxZero f ha h z r hr] at he
  have hi := (smul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hp.ne')
  simp only [SchwartzMap.smulLeftCLM_apply_apply (EuclideanSpace.proj i).hasTemperateGrowth]
  change (∫ w : Direction n, (z + r • w.val) i • f (z + r • w.val) ∂surfaceMeasure n) = 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul]
  rw [integral_add (sphereIntegrable (by fun_prop)) (sphereIntegrable (by fun_prop)),
    integral_smul, integral_smul, h z r hr, hi, smul_zero, smul_zero, add_zero]

private def point (z : E n) (r : ℝ) (w : Direction n) := z + r • w.val

@[fun_prop] private lemma contPoint (z : E n) (r : ℝ) : Continuous (point z r) := by
  unfold point
  fun_prop

private def vars (z : E n) (r : ℝ) (i : Fin n) : C(Direction n, ℝ) :=
  ⟨fun w => point z r w i, by fun_prop⟩

private lemma polynomial (ha : 0 ≤ A) (z : E n) (r : ℝ) (hr : A + ‖z‖ < r)
    (p : MvPolynomial (Fin n) ℝ) (f : SchwartzMap (E n) ℂ) (h : Means A f) :
    (∫ w : Direction n, (MvPolynomial.aeval (vars z r) p) w • f (point z r w)
      ∂surfaceMeasure n) = 0 := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [MvPolynomial.aeval_C]
    change (∫ w : Direction n, c • f (z + r • w.val) ∂surfaceMeasure n) = 0
    rw [integral_smul, h z r hr, smul_zero]
  | add p q ih jh =>
    simp only [map_add, ContinuousMap.add_apply, add_smul]
    rw [integral_add (sphereIntegrable (by fun_prop)) (sphereIntegrable (by fun_prop)),
      ih f h, jh f h, add_zero]
  | mul_X p i ih =>
    have he := ih _ (coord f ha h i)
    simp only [map_mul, MvPolynomial.aeval_X, ContinuousMap.mul_apply, mul_smul]
    rw [SchwartzMap.smulLeftCLM_apply (EuclideanSpace.proj i).hasTemperateGrowth] at he
    exact he

private lemma allTests (ha : 0 ≤ A) (z : E n) (r : ℝ) (hr : A + ‖z‖ < r)
    (f : SchwartzMap (E n) ℂ) (h : Means A f) (g : C(Direction n, ℝ)) :
    (∫ w : Direction n, g w • f (point z r w) ∂surfaceMeasure n) = 0 := by
  let B := (MvPolynomial.aeval (R := ℝ) (vars z r)).range
  have hp := lt_of_le_of_lt (add_nonneg ha (norm_nonneg z)) hr
  have sep : B.SeparatesPoints := by
    intro x y hxy
    have hne : point z r x ≠ point z r y := by
      unfold point
      intro e
      exact hxy (Subtype.ext (smul_right_injective _ hp.ne' (add_left_cancel e)))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (point z r x).ofLp ≠ (point z r y).ofLp from
      fun e => hne (WithLp.ofLp_injective _ e))
    have hv : vars z r i ∈ B := ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ i⟩
    exact ⟨_, ⟨vars z r i, hv, rfl⟩, hi⟩
  have hg : g ∈ B.topologicalClosure := by
    rw [AN13.realStoneWeierstrass B sep]
    exact Algebra.mem_top
  let T := fun u : C(Direction n, ℝ) => ∫ w, u w • f (point z r w) ∂surfaceMeasure n
  have hc : Continuous T := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    apply continuousAt_of_dominated (F := fun (v : C(Direction n, ℝ)) w => v w • f (point z r w))
      (bound := fun w => (‖u‖ + 1) * ‖f (point z r w)‖)
    · exact Eventually.of_forall fun v => (sphereIntegrable (g := fun w => v w • f (point z r w))
        (by fun_prop)).aestronglyMeasurable
    · filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖u‖ < ‖u‖ + 1 by linarith))] with v hv
      filter_upwards with w
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((v.norm_coe_le_norm w).trans (le_of_lt hv)) (norm_nonneg _)
    · exact sphereIntegrable (by fun_prop)
    · filter_upwards with w
      exact (show Continuous (fun v : C(Direction n, ℝ) => v w) by fun_prop).continuousAt.smul continuousAt_const
  have hs : closure (B : Set C(Direction n, ℝ)) ⊆ {u | T u = 0} := by
    apply closure_minimal _ (isClosed_eq hc continuous_const)
    rintro _ ⟨p, rfl⟩
    exact polynomial ha z r hr p f h
  exact hs hg

private lemma component (ha : 0 ≤ A) (z : E n) (r : ℝ) (hr : A + ‖z‖ < r)
    (f : SchwartzMap (E n) ℂ) (h : Means A f) (L : ℂ →L[ℝ] ℝ) (w : Direction n) :
    L (f (point z r w)) = 0 := by
  have := (PolarVolume.sphere n).2.1
  let g : C(Direction n, ℝ) := ⟨fun y => L (f (point z r y)), by fun_prop⟩
  have hi : Integrable (fun y => g y • f (point z r y)) (surfaceMeasure n) :=
    sphereIntegrable (by fun_prop)
  have he := L.integral_comp_comm hi
  rw [allTests ha z r hr f h g, map_zero] at he
  simp only [map_smul, smul_eq_mul] at he
  have hc : Continuous (fun y => g y * g y) := by fun_prop
  have hz := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (g y))
    (sphereIntegrable hc)).mp he
  have eq := (Continuous.ae_eq_iff_eq (surfaceMeasure n) hc continuous_const).mp hz
  exact mul_self_eq_zero.mp (congrFun eq w)

theorem sphereMoments : Expected.sphereMoments := by
  intro n hn f A ha h z r hr
  refine ⟨mass f ha h z r hr, ?_⟩
  intro x hx
  have hp := lt_of_le_of_lt (add_nonneg ha (norm_nonneg z)) hr
  rw [mem_sphere, dist_eq_norm] at hx
  let w : Direction n := ⟨r⁻¹ • (x-z), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      hx, inv_mul_cancel₀ hp.ne']⟩
  have hw : point z r w = x := by
    simp [point, w, smul_inv_smul₀ hp.ne']
  rw [← hw]
  exact Complex.ext (component ha z r hr f h Complex.reCLM w)
    (component ha z r hr f h Complex.imCLM w)

end JointExpansions.AN16
