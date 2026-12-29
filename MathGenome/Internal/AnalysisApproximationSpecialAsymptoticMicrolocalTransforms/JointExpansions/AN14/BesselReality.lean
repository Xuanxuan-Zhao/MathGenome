import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BesselReality
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_SECOND
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Batteries.Tactic.OpenPrivate

open Complex Filter Set
open scoped Topology Real ComplexConjugate
noncomputable section
namespace JointExpansions.AN14
open private scaled_deriv from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_SECOND

private abbrev G (ν : ℂ) := cylinderCore (-1) ν

/-- The entire quotient of the core derivative by its argument. -/
private def H (ν w : ℂ) :=
  deriv (regularizedHGFun 0 {ν+1}) (-1 * (w/2)^2) * (-1/2)

private lemma Hd (ν : ℂ) : Differentiable ℂ (H ν) := by
  have d : Differentiable ℂ (deriv (regularizedHGFun 0 {ν+1})) :=
    fun w => (analyticAt_regularizedHGFun_zero w).deriv.differentiableAt
  unfold H
  fun_prop

private lemma Gd (ν w : ℂ) : HasDerivAt (G ν) (w * H ν w) w := by
  have d := ((hasDerivAt_id' w).div_const 2 |>.pow 2).const_mul (-1)
  have a : AnalyticAt ℂ (regularizedHGFun 0 {ν+1}) (-1 * (w/2)^2) :=
    analyticAt_regularizedHGFun_zero _
  convert a.differentiableAt.hasDerivAt.comp w d using 1
  · rfl
  unfold H
  ring

private lemma scale (ν : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    w * deriv (besselJ ν) w = (w/2)^ν * (ν * G ν w + w^2 * H ν w) := by
  rw [scaled_deriv ν (u := G ν) (fun z => (Gd ν z).differentiableAt)
    (fun z hz => (cylinder_expansion ν z hz).1) hw, (Gd ν w).deriv]
  ring

private lemma Hode (ν : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    (2*ν+2) * H ν w + w * deriv (H ν) w = -G ν w := by
  let u := fun x : ℂ => ν * G ν x + x^2 * H ν x
  have du (x : ℂ) := ((Gd ν x).const_mul ν).add
    (((hasDerivAt_id' x).pow 2).mul ((Hd ν x).hasDerivAt))
  have e := scaled_deriv ν (f := fun x => x * deriv (besselJ ν) x)
    (u := u) (fun x => (du x).differentiableAt) (fun _ => scale ν) hw
  have d := (hasDerivAt_id' w).fun_mul (analyticAt_besselJ ν hw).deriv.differentiableAt.hasDerivAt
  rw [d.deriv, show deriv u w = _ from (du w).deriv] at e
  have a := (first_ode ν w hw).1
  rw [(cylinder_expansion ν w hw).1] at a
  have hn := slitPlane_ne_zero hw
  have hp : (w/2)^ν ≠ 0 := cpow_ne_zero_iff.mpr (.inl (div_ne_zero hn (by norm_num)))
  apply mul_left_cancel₀ (mul_ne_zero hp (pow_ne_zero 2 hn))
  dsimp [u, G] at *
  linear_combination a - e

private def flux (ν : ℝ) (z : ℂ) (t : ℝ) :=
  (↑(t ^ (2*ν+2)) : ℂ) * H ν (z*t)

private lemma flux_d (ν : ℝ) (z : ℂ) (hz : z.im ≠ 0) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (flux ν z) (↑(t ^ (2*ν+2-1)) * -G ν (z*t)) t := by
  let p := 2*ν+2
  have h := Hode ν (w := z*t) (Or.inr (by simpa using mul_ne_zero hz ht.ne'))
  have d := ((hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.ne')).ofReal_comp
  have e := ((Hd ν (z*t)).hasDerivAt.comp (↑t : ℂ) ((hasDerivAt_id' (↑t : ℂ)).const_mul z)).comp_ofReal
  convert d.mul e using 1
  · rfl
  simp only [Function.comp_apply, one_mul, mul_one]
  rw [show t^p = t^(p-1)*t by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]]
  rw [← h]
  dsimp [p]
  push_cast
  ring

/-- The imaginary part of the weighted boundary term after division by z,
scaled so its derivative is nonnegative. -/
private def energy (ν : ℝ) (z : ℂ) (t : ℝ) :=
  -z.im * (z * flux ν z t * conj (G ν (z*t))).im

private lemma energy_d (ν : ℝ) (z : ℂ) (hz : z.im ≠ 0) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (energy ν z)
      (z.im^2 * t^(2*ν+2-1) *
        (normSq (G ν (z*t)) + normSq (z*t) * normSq (H ν (z*t)))) t := by
  have d := ((Gd ν (z*t)).comp (↑t : ℂ) ((hasDerivAt_id' (↑t : ℂ)).const_mul z)).comp_ofReal
  have e := ((flux_d ν z hz t ht).const_mul z).mul d.star
  have a := (imCLM.hasFDerivAt.comp_hasDerivAt t e).const_mul (-z.im)
  convert a using 1
  · rfl
  simp only [imCLM_apply, star_def, Function.comp_apply, mul_one]
  unfold flux
  rw [show t^(2*ν+2) = t^(2*ν+2-1)*t by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]]
  generalize G ↑ν (z * ↑t) = g
  generalize H ↑ν (z * ↑t) = h
  generalize t ^ (2*ν+2-1) = r
  simp [Complex.normSq_apply]
  ring

private lemma simple_slit (ν z : ℂ) (hs : z ∈ slitPlane) (hg : G ν z = 0) :
    H ν z ≠ 0 := by
  intro he
  have h := scale ν hs
  rw [hg, he, mul_zero, mul_zero, add_zero, mul_zero] at h
  have hd := (mul_eq_zero.mp h).resolve_left (slitPlane_ne_zero hs)
  have hj := (cylinder_expansion ν z hs).1
  change besselJ ν z = _ * G ν z at hj
  rw [hg, mul_zero] at hj
  have hw := (bessel_second.2.2.2.2.2.1 ν z hs).1
  simp only [wronskian, hj, hd, zero_mul, sub_zero] at hw
  exact (div_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (slitPlane_ne_zero hs))) hw.symm

private lemma real_zero (ν : ℝ) (hν : -1 < ν) (z : ℂ) (hg : G ν z = 0)
    (h0 : G ν 0 ≠ 0) : z.im = 0 := by
  by_contra hz
  have hp : 0 < 2*ν+2 := by linarith
  have cg : Continuous (G ν) := continuous_iff_continuousAt.mpr
    fun w => (Gd ν w).continuousAt
  have ch := (Hd ν).continuous
  have cp := Real.continuous_rpow_const hp.le
  have ce : Continuous (energy ν z) := by
    have cw : Continuous (fun t : ℝ => z * ↑t) := by fun_prop
    have cf : Continuous (flux ν z) := (continuous_ofReal.comp cp).mul (ch.comp cw)
    exact continuous_const.mul (continuous_im.comp ((continuous_const.mul cf).mul
      (continuous_conj.comp (cg.comp cw))))
  have hm : MonotoneOn (energy ν z) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ce.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (energy_d ν z hz t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(energy_d ν z hz t ht.1).deriv]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos ht.1 _).le)
        (add_nonneg (normSq_nonneg _) (mul_nonneg (normSq_nonneg _) (normSq_nonneg _)))
  have e0 : energy ν z 0 = 0 := by simp [energy, flux, Real.zero_rpow hp.ne']
  have e1 : energy ν z 1 = 0 := by simp [energy, hg]
  have zero (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : energy ν z x = 0 := by
    have h := Ioo_subset_Icc_self hx
    exact le_antisymm ((hm h (right_mem_Icc.mpr zero_le_one) hx.2.le).trans_eq e1)
      (e0.symm.trans_le (hm (left_mem_Icc.mpr zero_le_one) h hx.1.le))
  have c : Continuous (fun t : ℝ => G ν (z*t)) := by fun_prop
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, G ν (z*t) ≠ 0 :=
    (c.continuousAt.eventually_ne (by simpa using h0 : G ν (z*↑(0:ℝ)) ≠ 0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, hgt, ht⟩ := (ev.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  have eq : energy ν z =ᶠ[𝓝 t] fun _ => 0 :=
    (isOpen_Ioo.eventually_mem ht).mono zero
  have d := (energy_d ν z hz t ht.1).deriv
  rw [eq.deriv_eq, deriv_const] at d
  exact (mul_pos (mul_pos (sq_pos_of_ne_zero hz) (Real.rpow_pos_of_pos ht.1 _))
    (add_pos_of_pos_of_nonneg (normSq_pos.mpr hgt)
      (mul_nonneg (normSq_nonneg _) (normSq_nonneg _)))).ne d

theorem besselReality : Specs.besselReality := by
  intro ν hν z hz
  have h0 : G ν 0 ≠ 0 := by
    rw [G, (cylinder_core (-1) ν).2.1]
    exact div_ne_zero one_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hn : z ≠ 0 := by rintro rfl; exact h0 hz
  refine ⟨hn, real_zero ν hν z hz h0, ?_⟩
  change deriv (G ν) z ≠ 0
  rw [(Gd ν z).deriv]
  apply mul_ne_zero hn
  by_cases hs : z ∈ slitPlane
  · exact simple_slit ν z hs hz
  have hneg : -z ∈ slitPlane := by
    simp [slitPlane] at hs
    exact Or.inl (by
      rw [neg_re, neg_pos]
      exact lt_of_le_of_ne hs.1 (fun e => hn (Complex.ext e hs.2)))
  have hgz : G ν (-z) = 0 := by simpa [G, cylinderCore, neg_div] using hz
  simpa [H, neg_div] using simple_slit ν (-z) hneg hgz

end JointExpansions.AN14
