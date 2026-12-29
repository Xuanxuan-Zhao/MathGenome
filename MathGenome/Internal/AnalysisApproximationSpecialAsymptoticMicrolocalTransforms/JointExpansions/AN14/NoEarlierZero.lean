import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.NoEarlierZero
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_FIRST
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv

open Complex Set Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

private lemma integralOrder (n : ℕ) (z : ℂ) :
    besselJ n z = (z / 2)^n * cylinderCore (-1) n z := by
  simp [besselJ, cylinderCore, cpow_natCast]

private lemma analyticJ (n : ℕ) (z : ℂ) : AnalyticAt ℂ (besselJ n) z := by
  rw [show besselJ n = _ from funext (integralOrder n)]
  exact (show AnalyticAt ℂ (fun w : ℂ => w / 2) z from
    analyticAt_id.div_const).pow _ |>.mul ((cylinder_core (-1) n).1 z trivial)

private def realJ (n : ℕ) (x : ℝ) := (besselJ n x).re

private lemma realJ_deriv (n : ℕ) :
    deriv (realJ n) = fun x : ℝ => (deriv (besselJ n) x).re := by
  funext x
  exact (analyticJ n x).differentiableAt.hasDerivAt.real_of_complex.deriv

private lemma realJ_cont (n : ℕ) : Continuous (realJ n) :=
  continuous_iff_continuousAt.mpr fun x =>
    (analyticJ n x).differentiableAt.hasDerivAt.real_of_complex.continuousAt

private lemma initialPositive (n : ℕ) : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < realJ n x := by
  have hc : ContinuousAt (fun x : ℝ => (cylinderCore (-1) n x).re) 0 :=
    continuous_re.continuousAt.comp
      (((cylinder_core (-1) n).1 _ trivial).continuousAt.comp continuous_ofReal.continuousAt)
  have hp : 0 < (cylinderCore (-1) n ((0 : ℝ) : ℂ)).re := by
    rw [ofReal_zero, (cylinder_core (-1) n).2.1, add_comm, Gamma_nat_eq_factorial,
      ← ofReal_natCast, ← ofReal_one, ← ofReal_div, ofReal_re]
    positivity
  have he : ∀ᶠ x : ℝ in 𝓝 0, 0 < (cylinderCore (-1) n x).re :=
    continuousAt_const.eventually_lt hc hp
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h hx
  change 0 < x at hx
  rw [realJ, integralOrder, show ((x : ℂ) / 2)^n = ↑((x / 2)^n) by push_cast; rfl,
    re_ofReal_mul]
  exact mul_pos (by positivity) h

private lemma realJ_ode (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x^2 * deriv (deriv (realJ n)) x + x * deriv (realJ n) x +
      (x^2 - (n : ℝ)^2) * realJ n x = 0 := by
  have h := congrArg Complex.re (first_ode n x (ofReal_mem_slitPlane.mpr hx)).1
  rw [realJ_deriv, (analyticJ n x).deriv.differentiableAt.hasDerivAt.real_of_complex.deriv]
  rw [← ofReal_pow, ← ofReal_natCast, ← ofReal_pow, ← ofReal_sub,
    add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, zero_re] at h
  exact h

private lemma maximum_nonpos {f : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax f a)
    (hc : ContinuousAt f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! hp
  have hl := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hm, hl] with y h k using le_antisymm h k
  rw [he.deriv.deriv_eq] at hp
  simp at hp

theorem noEarlierZero : Specs.noEarlierZero := by
  intro n hn x hx hb hz
  obtain ⟨y, hy, hy0, hyx⟩ := ((initialPositive n).and
    (Filter.Eventually.and (show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin) (eventually_lt_nhds hx |>.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.le)
    (realJ_cont n).continuousOn
  have hp : 0 < realJ n a := hy.trans_le (hm (show y ∈ Icc 0 x from ⟨le_of_lt hy0, hyx.le⟩))
  have ha0 : 0 < a := ha.1.lt_of_ne (by
    rintro rfl
    simp [realJ, integralOrder, zero_pow hn.ne'] at hp)
  have hax : a < x := ha.2.lt_of_ne (by
    rintro rfl
    simp [realJ, hz] at hp)
  have hl := hm.isLocalMax (Icc_mem_nhds ha0 hax)
  have h2 := maximum_nonpos hl (realJ_cont n).continuousAt
  have hode := realJ_ode n ha0
  rw [hl.deriv_eq_zero, mul_zero, add_zero] at hode
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ)^2 - 1/4 by nlinarith)
  have hlt : a^2 < (n : ℝ)^2 := by
    nlinarith [sq_lt_sq' (by linarith : -Real.sqrt ((n : ℝ)^2 - 1/4) < a) (hax.trans_le hb)]
  exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h2)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hp)).ne hode

theorem turningOverlap : Specs.turningOverlap := by
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  have h1 := Real.one_le_rpow h.le (by norm_num : (0 : ℝ) ≤ 1/3)
  have h2 := Real.rpow_lt_rpow_of_exponent_lt h (by norm_num : (1/3 : ℝ) < 1)
  rw [Real.rpow_one] at h2
  refine ⟨sub_pos.mpr h2, Real.lt_sqrt_of_sq_lt ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le)]

end JointExpansions.AN14
