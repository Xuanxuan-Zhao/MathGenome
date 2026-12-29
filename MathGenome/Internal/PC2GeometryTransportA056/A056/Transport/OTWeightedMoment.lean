import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeightedMoment
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace A056.OT
variable {d : ℕ} {K : ℝ} {V h : E d → ℝ}

private lemma radialLower (hV : Differentiable ℝ V)
    (hc : ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2)) (x : E d) :
    K * ‖x‖ ^ 2 - ‖fderiv ℝ V 0‖ * ‖x‖ ≤ fderiv ℝ V x x := by
  let f : ℝ → ℝ := fun t => V (t • x) - K / 2 * (t^2 * ‖x‖^2)
  have cv : ConvexOn ℝ Set.univ f := by
    simpa [f, Function.comp_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
      hc.comp_linearMap ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight x)
  have df (t : ℝ) : HasDerivAt f (fderiv ℝ V (t • x) x -
      K / 2 * (2 * t * ‖x‖^2)) t := by
    have ht : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    simpa [Function.comp_def, f] using!
      ((hV (t • x)).hasFDerivAt.comp_hasDerivAt t ht).sub
        ((((hasDerivAt_id' t).pow 2).mul_const (‖x‖^2)).const_mul (K / 2))
  have a := cv.monotoneOn_deriv (fun t _ => (df t).differentiableAt)
    (Set.mem_univ 0) (Set.mem_univ 1) zero_le_one
  rw [(df 0).deriv, (df 1).deriv, zero_smul, one_smul] at a
  have b := (fderiv ℝ V 0).le_opNorm x
  rw [Real.norm_eq_abs] at b
  linarith [(abs_le.mp b).1]

private lemma radialIntegral {g : E d → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) :
    Integrable (fun x => fderiv ℝ g x x) ∧
    (∫ x, fderiv ℝ g x x) = -(d : ℝ) * ∫ x, g x := by
  let e : Fin d → E d := fun i => EuclideanSpace.single i 1
  let p : Fin d → E d →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let F := fun i x => p i x * fderiv ℝ g x (e i)
  have sum : (fun x => fderiv ℝ g x x) = fun x => ∑ i, F i x := by
    funext x
    have he : ∑ i, p i x • e i = x := by
      ext j
      simp [p, e, Pi.single_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, F] using
      (congrArg (fderiv ℝ g x) he).symm
  have hi (i) : Integrable (F i) := by
    exact ((p i).continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ (e i)).mul_left (f := ⇑(p i)))
  rw [sum]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  have ibp (i) : (∫ x, F i x) = - ∫ x, g x := by
    have a : (fun x => fderiv ℝ (p i) x (e i) * g x) = g := by
      funext x
      rw [(p i).hasFDerivAt.fderiv]
      simp [p, e]
    rw [show (∫ x, F i x) = _ from integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := ⇑(p i)) (g := g) (v := e i)
      (by rw [a]; exact hg.continuous.integrable_of_hasCompactSupport hs)
      (hi i) (((p i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
        (hs.mul_left (f := ⇑(p i))))
      (fun x _ => (p i).differentiableAt) (fun x _ => hg.differentiable one_ne_zero x), a]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [ibp]

private lemma youngBound (hK : 0 < K) {r m a b u v : ℝ}
    (hv : K * r^2 - m*r ≤ v) (hu : |u| ≤ b*r) :
    2*a*u - a^2*v + K/4 * (r^2 * a^2) ≤ m^2/K * a^2 + 4/K * b^2 := by
  have h₁ : m*r ≤ K/4*r^2 + m^2/K := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hK]
    nlinarith only [sq_nonneg (K*r/2 - m)]
  have h₂ : 2*a*u ≤ K/4*(r^2*a^2) + 4/K*b^2 := by
    have h₃ := (le_abs_self (a*u)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg a) : |a*u| ≤ |a| *(b*r))
    have h₄ := sq_nonneg (K*r*|a|/2 - 2*b)
    rw [div_mul_eq_mul_div 4, ← sub_le_iff_le_add', le_div_iff₀ hK]
    nlinarith only [h₄, mul_le_mul_of_nonneg_right h₃ hK.le,
      congrArg (fun z => K^2*r^2*z) (sq_abs a)]
  linarith only [h₂, show 0 ≤ K*r^2*a^2 by positivity, mul_le_mul_of_nonneg_right hv (sq_nonneg a),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg a)]

private lemma estimate (hK : 0 < K) (hV : ContDiff ℝ 1 V)
    (hc : ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2))
    (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) :
    (∫ x, exp (-V x) * (‖x‖^2 * h x^2)) ≤
    ((d + ‖fderiv ℝ V 0‖^2/K + 4/K) / (K/4)) *
      ((∫ x, exp (-V x) * h x^2) + ∫ x, exp (-V x) * ‖fderiv ℝ h x‖^2) := by
  let w := fun x => exp (-V x)
  let g := fun x => w x * h x^2
  let L := fun x => w x * (‖x‖^2 * h x^2)
  let G := fun x => w x * ‖fderiv ℝ h x‖^2
  let A := ‖fderiv ℝ V 0‖^2/K
  let B := 4/K
  have hw : ContDiff ℝ 1 w := hV.neg.exp
  have hg : ContDiff ℝ 1 g := hw.mul (hh.pow 2)
  have hs₂ : HasCompactSupport (fun x => h x^2) :=
    hs.comp_left (g := fun a : ℝ => a^2) (by simp)
  have sg : HasCompactSupport g := hs₂.mul_left (f := w)
  have ig : Integrable g := hg.continuous.integrable_of_hasCompactSupport sg
  have cL : Continuous L := by
    unfold L
    exact hw.continuous.mul ((continuous_norm.pow 2).mul (hh.continuous.pow 2))
  have sL : HasCompactSupport L := by
    exact (hs₂.mul_left (f := fun x : E d => ‖x‖^2)).mul_left (f := w)
  have iL : Integrable L := cL.integrable_of_hasCompactSupport sL
  have sG : HasCompactSupport (fun x => ‖fderiv ℝ h x‖^2) :=
    (hs.fderiv ℝ).comp_left (g := fun a : E d →L[ℝ] ℝ => ‖a‖^2) (by simp)
  have cG : Continuous G := by
    exact hw.continuous.mul ((hh.continuous_fderiv one_ne_zero).norm.pow 2)
  have iG : Integrable G := cG.integrable_of_hasCompactSupport (sG.mul_left (f := w))
  obtain ⟨ir, hr⟩ := radialIntegral hg sg
  have pt (x : E d) : fderiv ℝ g x x + K/4 * L x ≤ A * g x + B * G x := by
    have df := (((hV.differentiable one_ne_zero x).hasFDerivAt.neg.exp).mul
      ((hh.differentiable one_ne_zero x).hasFDerivAt.pow 2)).fderiv
    have hu := (fderiv ℝ h x).le_opNorm x
    rw [Real.norm_eq_abs] at hu
    have hy := youngBound (a := h x) hK
      (radialLower (hV.differentiable one_ne_zero) hc x) hu
    unfold L A B G g w
    erw [df]
    simp only [Pi.neg_apply, add_apply, smul_apply,
      neg_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    linarith only [mul_le_mul_of_nonneg_left hy (exp_pos (-V x)).le]
  have hi := integral_mono (ir.add (iL.const_mul (K/4)))
    ((ig.const_mul A).add (iG.const_mul B)) pt
  simp only [Pi.add_apply] at hi
  rw [integral_add ir (iL.const_mul _), integral_add (ig.const_mul _) (iG.const_mul _),
    hr, integral_const_mul, integral_const_mul, integral_const_mul] at hi
  change (∫ x, L x) ≤ ((d + A + B) / (K/4)) * ((∫ x, g x) + ∫ x, G x)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < K/4)]
  have h₁ : 0 ≤ ∫ x, g x := integral_nonneg fun x => mul_nonneg (exp_pos _).le (sq_nonneg _)
  have h₂ : 0 ≤ ∫ x, G x := integral_nonneg fun x => mul_nonneg (exp_pos _).le (sq_nonneg _)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  linarith only [hi, mul_nonneg hB h₁, mul_nonneg (add_nonneg (Nat.cast_nonneg d) hA) h₂]

theorem weightedMoment : Spec.weightedMoment := by
  unfold Spec.weightedMoment
  intro d _ K hK V hV hc h₀ hf γ
  let C := ((d + ‖fderiv ℝ V 0‖^2/K + 4/K) / (K/4))
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro h hh hs
  have normalize (f : E d → ℝ) :
      (∫ x, f x ∂γ) = ((gibbsMass V)⁻¹).toReal * ∫ x, exp (-V x) * f x := by
    unfold γ gibbsLaw
    simp only [ProbabilityMeasure.coe_mk]
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
      (by have := hV.continuous; fun_prop) (by simp)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (exp_pos _).le]
  simp only [gradient, LinearIsometryEquiv.norm_map]
  rw [normalize, normalize, normalize, ← mul_add, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left
    (estimate hK hV hc (hh.of_le (by simp)) hs) ENNReal.toReal_nonneg

end A056.OT
