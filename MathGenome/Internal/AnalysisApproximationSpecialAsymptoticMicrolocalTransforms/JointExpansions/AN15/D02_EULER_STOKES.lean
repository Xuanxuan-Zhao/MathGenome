import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D02_EULER_STOKES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D02_LAPLACE_SUM
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open MeasureTheory Set Filter Topology Complex
namespace JointExpansions.AN15
noncomputable section
namespace Euler
open EulerSpec

lemma germ : HasBorelGerm coeff B := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with s hs
  have h (n : ℕ) : coeff n / (n.factorial : ℂ) = 1 :=
    div_self (by exact_mod_cast (Nat.factorial_pos n).ne' : (n.factorial : ℂ) ≠ 0)
  simp only [h, one_mul]
  exact hasSum_geometric_of_norm_lt_one (by simpa [Metric.mem_ball] using hs)

lemma imag (t θ : ℝ) : (polarPoint t θ).im = t * Real.sin θ := by
  simp [polarPoint, mul_comm I, exp_ofReal_mul_I_im]

lemma slit {θ : ℝ} (h : Real.sin θ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    1 - polarPoint t θ ∈ slitPlane := by
  rcases ht.eq_or_lt with rfl | hp
  · simp [polarPoint]
  exact mem_slitPlane_iff.mpr (.inr (by simp [imag, hp.ne', h]))

lemma sideProof {θ : ℝ} (h : Real.sin θ ≠ 0) : side θ := by
  have hn (t : ℝ) (ht : 0 ≤ t) : 1 - polarPoint t θ ≠ 0 := slitPlane_ne_zero (slit h ht)
  have hd (t : ℝ) (ht : 0 ≤ t) : DifferentiableAt ℂ B (polarPoint t θ) :=
    (by unfold B; exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv (hn t ht))
  have hb (t : ℝ) (_ : 0 ≤ t) : ‖B (polarPoint t θ)‖ ≤ |Real.sin θ|⁻¹ * Real.exp (0*t) := by
    rw [B, norm_inv, zero_mul, Real.exp_zero, mul_one]
    apply inv_anti₀ (abs_pos.mpr h)
    have e : (1 - polarPoint t θ) * exp (↑(-θ) * I) = exp (↑(-θ) * I) - t := by
      rw [sub_mul, one_mul, polarPoint, mul_assoc, ← exp_add,
        show I * (θ : ℂ) + ↑(-θ) * I = 0 by push_cast; ring, exp_zero, mul_one]
    have b := abs_im_le_norm ((1 - polarPoint t θ) * exp (↑(-θ) * I))
    rw [norm_mul, e, sub_im, exp_ofReal_mul_I_im, Real.sin_neg, ofReal_im, sub_zero,
      abs_neg, norm_exp_ofReal_mul_I, mul_one] at b
    exact b
  have ha (n : ℕ) : ‖coeff n‖ ≤ 1 * (1 : ℝ)^n * n.factorial := by simp [coeff]
  refine ⟨((directionalBorelLaplace coeff 1 1 ha).2 B θ _ 0 germ le_rfl hd hb).2, ?_⟩
  intro z hz hw
  obtain ⟨hc, hi, hd'⟩ := rayLaplace B θ _ 0 le_rfl hd hb z hz hw
  refine ⟨hc, hd'.differentiableAt, ?_⟩
  let u := exp (I * θ)
  let k := directionalKernel B θ z
  have eq : z⁻¹ * u * ((∫ t in Ici (0 : ℝ), k t) +
      u * (∫ t in Ici (0 : ℝ), -(t : ℂ) * k t)) = 1 := by
    rw [← integral_const_mul, ← integral_add hc.2 (hi.const_mul u), integral_Ici_eq_integral_Ioi]
    have m := (BorelLaplace.moment coeff θ hz hw 0).2
    rw [pow_zero, mul_one, show coeff 0 = 1 by simp [coeff]] at m
    refine Eq.trans ?_ m
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ne := hn t (le_of_lt ht)
    simp only [directionalKernel, BorelLaplace.term, B, pow_zero, coeff, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    change _ + u * (-(t : ℂ) * _) = _
    rw [show u * (-(t : ℂ) * (exp (-polarPoint t θ / z) * (1 - polarPoint t θ)⁻¹)) =
      -polarPoint t θ * (exp (-polarPoint t θ / z) * (1 - polarPoint t θ)⁻¹) by
        unfold polarPoint u; ring]
    field_simp
    ring
  unfold ode F
  change directionalSum B θ z - z * directionalSum B θ z - z ^ 2 * deriv (directionalSum B θ) z = 1
  rw [hd'.deriv]
  unfold directionalSum
  rw [← eq]
  unfold u k
  field_simp
  ring


def E (z s : ℂ) := exp (-s / z)
def P (z : ℂ) (g : ℂ → ℂ) (s : ℂ) := -g s - E z 1 * log (1 - s)
def Q (z : ℂ) (g : ℂ → ℂ) (s : ℂ) := -g s - E z 1 * log (s - 1)

lemma primitive (z : ℂ) : ∃ g, ∀ s : ℂ, HasDerivAt g (dslope (E z) 1 s) s := by
  have he : Differentiable ℂ (E z) := by unfold E; fun_prop
  have hd : Differentiable ℂ (dslope (E z) 1) :=
    differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr he.differentiableOn)
  obtain ⟨g, hg⟩ := hd.isExactOn_univ
  exact ⟨g, fun s => hg s (mem_univ _)⟩

variable {z : ℂ} {g : ℂ → ℂ}

lemma rayDeriv (hg : ∀ s, HasDerivAt g (dslope (E z) 1 s) s)
    {θ : ℝ} (h : Real.sin θ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x => P z g (polarPoint x θ))
      (exp (I * θ) * directionalKernel B θ z t) t := by
  have aux (s : ℂ) (hs : 1 - s ∈ slitPlane) :
      HasDerivAt (P z g) (E z s * B s) s := by
    have hn := slitPlane_ne_zero hs
    have hn' : s ≠ 1 := (sub_ne_zero.mp hn).symm
    have d := (hg s).neg.sub ((((hasDerivAt_id' s).const_sub 1).clog hs).const_mul (E z 1))
    convert d using 1 <;> try rfl
    rw [dslope_of_ne _ hn', slope_def_field, B]
    simp only [div_eq_mul_inv]
    rw [show s - 1 = -(1 - s) by ring, inv_neg]
    ring
  simpa only [mul_one, one_mul, Function.comp_def, polarPoint, directionalKernel, E, mul_comm] using
    ((aux _ (slit h ht)).comp (↑t : ℂ) ((hasDerivAt_id' (↑t : ℂ)).mul_const (exp (I * θ)))).comp_ofReal

lemma farDeriv (hg : ∀ s, HasDerivAt g (dslope (E z) 1 s) s)
    (s : ℂ) (hs : 2 ≤ s.re) :
    HasDerivAt (Q z g) (-(E z s / (s - 1))) s := by
  have hp : s - 1 ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (by simp; linarith))
  have hn := sub_ne_zero.mp (slitPlane_ne_zero hp)
  have d := (hg s).neg.sub ((((hasDerivAt_id' s).sub_const 1).clog hp).const_mul (E z 1))
  convert d using 1 <;> try rfl
  rw [dslope_of_ne _ hn, slope_def_field]
  ring


lemma farLimit (hg : ∀ s, HasDerivAt g (dslope (E z) 1 s) s)
    {θ : ℝ} (hc : 0 < Real.cos θ)
    (hu : 0 < (exp (I * θ) / z).re) (hl : 0 < (exp (I * ↑(-θ)) / z).re) :
    Tendsto (fun t => Q z g (polarPoint t θ) - Q z g (polarPoint t (-θ))) atTop (𝓝 0) := by
  let b := min (exp (I * θ) / z).re (exp (I * ↑(-θ)) / z).re
  have hb : 0 < b := lt_min hu hl
  have lim : Tendsto (fun t : ℝ => Real.exp (-b * t) * (t + t)) atTop (𝓝 0) := by
    have l := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb
    simpa only [Real.rpow_one, zero_add, mul_add, add_mul, mul_comm] using l.add l
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [eventually_ge_atTop (2 / Real.cos θ), eventually_ge_atTop (0 : ℝ)] with t ht ht0
  let S := {s : ℂ | 2 ≤ s.re ∧ b * t ≤ (s / z).re}
  have cv : Convex ℝ S := by
    intro x hx y hy a d ha hd had
    change 2 ≤ x.re ∧ b * t ≤ (x / z).re at hx
    change 2 ≤ y.re ∧ b * t ≤ (y / z).re at hy
    simp only [S, mem_ofPred_eq, real_smul, add_div, mul_div_assoc, add_re, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hd]
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hd,
        congrArg (fun r => r * (b * t)) had]
  have mem (φ : ℝ) (he : Real.cos φ = Real.cos θ) (hm : b ≤ (exp (I * φ) / z).re) :
      polarPoint t φ ∈ S := by
    constructor
    · rw [polarPoint, mul_comm I, mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero,
        exp_ofReal_mul_I_re, he]
      exact (div_le_iff₀ hc).mp ht
    · rw [polarPoint, mul_div_assoc, mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero, mul_comm b]
      exact mul_le_mul_of_nonneg_left hm ht0
  have bd (s : ℂ) (hs : s ∈ S) : ‖deriv (Q z g) s‖ ≤ Real.exp (-b * t) := by
    have h : 1 ≤ ‖s - 1‖ := le_trans (by rw [sub_re, one_re]; linarith [hs.1]) (re_le_norm _)
    rw [(farDeriv hg s hs.1).deriv, norm_neg, norm_div, E, norm_exp, neg_div, neg_re]
    exact (div_le_self (Real.exp_pos _).le h).trans
      (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg hs.2))
  refine (cv.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (farDeriv hg s hs.1).differentiableAt) bd
    (mem (-θ) (Real.cos_neg _) (min_le_right _ _)) (mem θ rfl (min_le_left _ _))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [BorelLaplace.polarNorm ht0] using
    norm_sub_le (polarPoint t θ) (polarPoint t (-θ))

lemma homogeneous (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ jump z ∧ ode jump z = 0 := by
  have d := ((hasDerivAt_const z (2 * (Real.pi : ℂ) * I)).div (hasDerivAt_id' z) hz).mul
    (((hasDerivAt_const z (-1 : ℂ)).div (hasDerivAt_id' z) hz).cexp)
  refine ⟨d.differentiableAt, ?_⟩
  unfold ode
  rw [show deriv jump z = _ from d.deriv]
  simp only [jump, Pi.div_apply]
  field_simp
  ring

lemma branches {x y : ℂ} (hx : 0 < x.im) (hy : y.im < 0) :
    P z g x - P z g y = Q z g x - Q z g y + 2 * Real.pi * I * E z 1 := by
  have a : 0 < (x - 1).im := by simpa using hx
  have b : (y - 1).im < 0 := by simpa using hy
  unfold P Q
  rw [show 1 - x = -(x - 1) by ring, show 1 - y = -(y - 1) by ring]
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos a,
    arg_neg_eq_arg_add_pi_of_im_neg b, ofReal_sub, ofReal_add]
  ring

lemma jumpProof {θ : ℝ} (hs : 0 < Real.sin θ) (hc : 0 < Real.cos θ)
    (hu : 0 < (exp (I * θ) / z).re) (hl : 0 < (exp (I * ↑(-θ)) / z).re)
    (iu : DirectionalSumConverges B θ z) (il : DirectionalSumConverges B (-θ) z) :
    F θ z - F (-θ) z = jump z := by
  obtain ⟨g, hg⟩ := primitive z
  let H := fun t => P z g (polarPoint t θ) - P z g (polarPoint t (-θ))
  let K := fun (φ : ℝ) (t : ℝ) => exp (I * φ) * directionalKernel B φ z t
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivAt H (K θ t - K (-θ) t) t :=
    (rayDeriv hg hs.ne' ht).sub (rayDeriv hg (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hs.ne') ht)
  have lim : Tendsto H atTop (𝓝 (2 * Real.pi * I * E z 1)) := by
    have l := (farLimit hg hc hu hl).add_const (2 * Real.pi * I * E z 1)
    rw [zero_add] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (branches (by rw [imag]; exact mul_pos ht hs)
      (by rw [imag, Real.sin_neg]; exact mul_neg_of_pos_of_neg ht (neg_lt_zero.mpr hs))).symm
  have a : IntegrableOn (K θ) (Ioi 0) := (iu.2.mono_set Ioi_subset_Ici_self).const_mul _
  have b : IntegrableOn (K (-θ)) (Ioi 0) := (il.2.mono_set Ioi_subset_Ici_self).const_mul _
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' (f' := fun t => K θ t - K (-θ) t)
    hd (a.sub b) lim
  rw [integral_sub a b, show H 0 = 0 by simp [H, polarPoint], sub_zero] at eq
  unfold K at eq
  rw [integral_const_mul, integral_const_mul] at eq
  change directionalSum B θ z - directionalSum B (-θ) z = _
  unfold directionalSum jump
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, mul_assoc, mul_assoc, ← mul_sub, eq]
  unfold E
  ring

lemma positive {φ θ : ℝ} (h : |φ - θ| < Real.pi / 2) {r : ℝ} (hr : 0 < r) :
    0 < (exp (I * θ) / polarPoint r φ).re := by
  have he : exp (I * θ) / polarPoint r φ =
      exp (↑(θ - φ) * I) / (r : ℂ) := by
    rw [polarPoint, ofReal_sub, sub_mul, exp_sub, mul_comm (θ : ℂ), mul_comm (φ : ℂ)]
    ring
  rw [he, div_ofReal_re, exp_ofReal_mul_I_re]
  rw [abs_sub_comm] at h
  exact div_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp h)) hr

end Euler

open Euler EulerSpec in
theorem eulerStokes : EulerSpec.statement := by
  refine ⟨Euler.germ, ?_, homogeneous⟩
  intro θ ht hp
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith, hp⟩)
  have su := sideProof hs.ne'
  have sl := sideProof (θ := -θ) (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hs.ne')
  refine ⟨su, sl, ?_⟩
  rintro _ ⟨r, _, hr, φ, hφ, rfl⟩
  change |φ - 0| < Real.pi / 2 - θ at hφ
  obtain ⟨ha, hb⟩ := abs_lt.mp hφ
  have hz : polarPoint r φ ≠ 0 := by
    unfold polarPoint
    exact mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  have hu := positive (θ := θ) (φ := φ) (abs_lt.mpr ⟨by linarith, by linarith⟩) hr
  have hl := positive (θ := -θ) (φ := φ) (abs_lt.mpr ⟨by linarith, by linarith⟩) hr
  obtain ⟨iu, _, eu⟩ := su.2 _ hz hu
  obtain ⟨il, _, el⟩ := sl.2 _ hz hl
  exact ⟨eu, el, jumpProof hs hc hu hl iu il⟩

end
end JointExpansions.AN15
