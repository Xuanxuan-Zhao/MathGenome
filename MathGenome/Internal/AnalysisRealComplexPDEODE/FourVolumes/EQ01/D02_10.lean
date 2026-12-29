import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FormAction
import Mathlib.Analysis.Calculus.MeanValue

namespace FourVolumes.EQ01.D02_10
open MeasureTheory Triple.Spec Set Spec
universe v w

theorem regularity : Spec.regularity.{v,w} := by
  intro V H _ _ _ _ _ _ _ i T a M α hM ha hc x f
  obtain ⟨_, _, h⟩ := C06_06.lions.{0,v,w} M α 0 T hc.1
  refine ⟨(h i a ha hc f x).1, ?_⟩
  intro p hp
  obtain ⟨A, hA, he⟩ := FormAction.boundedAction hM ha
  refine ⟨A p.ofLp.1, ?_, A.le_of_opNorm_le hA _, hp.1, ?_⟩
  · filter_upwards [he p.ofLp.1, Triple.action_ae ha] with t ht ht' y
    rw [ht, ht']
  · apply eq_sub_of_add_eq
    apply Lp.ext
    filter_upwards [Lp.coeFn_add p.ofLp.2 (A p.ofLp.1), he p.ofLp.1, hp.2.1] with t ht hu hv
    rw [ht, Pi.add_apply, hu]
    exact hv

private lemma phase (s h : ℝ) :
    HasDerivAt (fun r => -r - s*r - r^2/2) (-(1+(s+h))) h := by
  have d := hasDerivAt_id' h
  convert (d.neg.sub (d.const_mul s)).sub ((d.pow 2).div_const 2) using 1
  ring

theorem scalar : Spec.scalar := by
  intro T
  let a : ℝ → ℝ →ₗ[ℝ] ℝ →ₗ⋆[ℝ] ℝ := fun t => (1+t) • LinearMap.mul ℝ ℝ
  have ha (t v w : ℝ) : a t v w = (1+t)*v*w := by
    change (1+t)*(v*w) = _
    ring
  refine ⟨a, ha, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v w
    simp only [ha]
    exact (show Continuous (fun t : ℝ => (1+t)*v*w) by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := T.val))]
      with t ht v w
    rw [ha, norm_mul, norm_mul, Real.norm_of_nonneg (by linarith [ht.1] : 0 ≤ 1+t)]
    gcongr
    exact ht.2.le
  · intro t ht v
    rw [ha, Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg ht.1 (sq_nonneg v)]
  · intro s hs x
    refine ⟨by simp [mult], ?_, ?_⟩
    · intro h _
      unfold mult
      convert (phase s h).exp.mul_const x using 1 <;> ring
    intro u hu du h hh
    let F := fun r : ℝ => Real.exp (-(-r - s*r - r^2/2)) * u r
    have dF (r : ℝ) (hr : r ∈ Icc 0 (T.val-s)) : HasDerivAt F 0 r := by
      unfold F
      convert (phase s r).neg.exp.mul (du r hr) using 1 <;> ring
    have hc : ContinuousOn F (Icc 0 (T.val-s)) :=
      fun r hr => (dF r hr).continuousAt.continuousWithinAt
    have e := constant_of_has_deriv_right_zero hc
      (fun r hr => (dF r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) h hh
    have e0 : F 0 = x := by simp [F, hu]
    rw [e0] at e
    change Real.exp (-(-h - s*h - h^2/2)) * u h = x at e
    rw [Real.exp_neg] at e
    rw [← e, mult, mul_inv_cancel_left₀ (Real.exp_ne_zero _)]
  · have ht := T.property
    refine ⟨T.val/2, T.val/2, by linarith, by linarith, by linarith, ?_⟩
    unfold mult
    intro he
    have := Real.exp_injective he
    nlinarith [sq_pos_of_pos ht]
end FourVolumes.EQ01.D02_10
