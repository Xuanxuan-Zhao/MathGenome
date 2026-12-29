import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaplaceDecay
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CoshSolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open MeasureTheory Filter Set Asymptotics
open scoped Topology
noncomputable section
namespace JointExpansions.AN14
namespace Laplace

def M (ν : ℂ) (n : ℕ) (z : ℂ) (t : ℝ) := (-(t : ℂ))^n * laplaceKernel ν z t
def F (ν : ℂ) (n : ℕ) (z : ℂ) := ∫ t in Ioi (1 : ℝ), M ν n z t

lemma shift : (fun u : ℝ => u+1) '' Ioi 0 = Ioi 1 := by
  ext t
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨x,hx,rfl⟩
    linarith
  · intro h
    exact ⟨t-1, by linarith, by ring⟩

lemma weight (a b : ℝ) (ha : 0 < a) (hb : -1 < b) (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ b * Real.exp (-a*u) * (u+2)^n) (Ioi 0) := by
  induction n generalizing b with
  | zero =>
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hb (show (0:ℝ) < 1 by norm_num) ha
  | succ n ih =>
    refine ((ih (b+1) (by linarith)).add ((ih b hb).const_mul 2)).congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [Pi.add_apply, Real.rpow_add_one (ne_of_gt (show u > 0 from hu)), pow_succ]
    ring

lemma poly (b u v : ℝ) (k : ℕ) (hk : b ≤ k) (hv : 1 ≤ v) (hu : v ≤ u+2) :
    v ^ b ≤ (u+2)^k := by
  refine (Real.rpow_le_rpow_of_exponent_le hv hk).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by linarith) hu _

variable {ν z : ℂ}

lemma re_b (h : -1/2 < ν.re) : -1 < (ν - 1/2).re := by
  simp
  linarith

lemma mint (h : -1/2 < ν.re) (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (M ν n z) (Ioi 1) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (ν - 1/2).re
  rw [← shift, integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := fun _ => 1)
    measurableSet_Ioi (fun u _ => ((hasDerivAt_id' u).add_const 1).hasDerivWithinAt)
    (fun _ _ _ _ he => add_right_cancel he)]
  simp only [abs_one, one_smul]
  refine (weight _ _ hz (re_b h) (k+n)).mono' (by unfold M laplaceKernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  change 0 < u at hu
  have he : (↑(u+1 : ℝ) : ℂ)^2 - 1 = ↑u * ↑(u+2 : ℝ) := by push_cast; ring
  rw [M, laplaceKernel, he, Complex.mul_cpow_ofReal_nonneg hu.le (by positivity)]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < u+1 by positivity), Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.norm_cpow_eq_rpow_re_of_pos hu,
    Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < u+2 by positivity), pow_add]
  calc
    _ ≤ (u+2)^n * (Real.exp (-z.re*u) * (u ^ (ν-1/2).re * (u+2)^k)) := by
      gcongr ?_ ^ n * (Real.exp ?_ * (_ * ?_))
      · linarith
      · linarith
      · exact poly _ _ _ _ hk (by linarith) le_rfl
    _ = _ := by ring

lemma fd (h : -1/2 < ν.re) (hz : 0 < z.re) (n : ℕ) :
    HasDerivAt (F ν n) (F ν (n+1) z) z := by
  have hs : {w : ℂ | z.re/2 < w.re} ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (half_lt_self hz))
  have hi := mint h (z := ↑(z.re/2)) (by simpa using half_pos hz) (n+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := M ν n)
    (F' := M ν (n+1)) hs (.of_forall fun w => by unfold M laplaceKernel; fun_prop)
    (mint h hz n) (mint h hz (n+1)).aestronglyMeasurable ?_ hi.norm ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w hw
    change z.re/2 < w.re at hw
    change 1 < t at ht
    simp only [M, laplaceKernel, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) (by linarith)))
      (norm_nonneg _)) (norm_nonneg _)
  · refine ae_of_all _ fun t w _ => ?_
    unfold M laplaceKernel
    convert (((hasDerivAt_id' w).neg.mul_const (t : ℂ)).cexp.mul_const
      (((t : ℂ)^2-1)^(ν-1/2))).const_mul ((-(t : ℂ))^n) using 1
    rw [pow_succ, Pi.neg_apply]
    ring

def P (ν z : ℂ) (t : ℝ) := Complex.exp (-z*t) * ((t : ℂ)^2-1)^(ν+1/2)

lemma pd (ν z : ℂ) (t : ℝ) (ht : t ∈ Ioi (1:ℝ)) :
    HasDerivAt (P ν z)
      (-z * (M ν 2 z t - M ν 0 z t) - (2*ν+1) * M ν 1 z t) t := by
  change 1 < t at ht
  have hp : (t : ℂ)^2-1 ∈ Complex.slitPlane := by
    left
    rw [← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    nlinarith
  have d := (((hasDerivAt_id' (t : ℂ)).const_mul (-z)).cexp.mul
    ((((hasDerivAt_id' (t : ℂ)).pow 2).sub_const 1).cpow_const (c := ν+1/2) hp)).comp_ofReal
  unfold P M laplaceKernel
  convert d using 1
  simp only [show ν+1/2-1 = ν-1/2 by ring, pow_one, Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
  rw [show ν+1/2 = ν-1/2+1 by ring, Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hp),
    Complex.cpow_one]
  ring

lemma feq (h : -1/2 < ν.re) (hz : 0 < z.re) :
    -z * (F ν 2 z - F ν 0 z) - (2*ν+1)*F ν 1 z = 0 := by
  have ha : 0 < (ν+1/2).re := by simp; linarith
  have hc : ContinuousAt (P ν z) 1 := by
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.continuousAt_cpow_const_of_re_pos (z := (↑(1:ℝ) : ℂ)^2-1)
      (by simp) ha).comp (f := fun t : ℝ => (t : ℂ)^2-1) (by fun_prop : ContinuousAt (fun t : ℝ => (t : ℂ)^2-1) 1)
  have hi : IntegrableOn (P ν z) (Ioi 1) := by
    rw [show P ν z = M (ν+1) 0 z by funext t; simp only [P,M,laplaceKernel,pow_zero,one_mul,show ν+1-1/2 = ν+1/2 by ring]]
    exact mint (by simp; linarith) hz 0
  have hab : IntegrableOn (fun t => M ν 2 z t - M ν 0 z t) (Ioi 1) :=
    (mint h hz 2).sub (mint h hz 0)
  have ha' := hab.const_mul (-z)
  have hb' := (mint h hz 1).const_mul (2*ν+1)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt (pd ν z)
    (ha'.sub hb') (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (pd ν z) (ha'.sub hb') hi)
  rw [integral_sub ha' hb', integral_const_mul, integral_const_mul,
    integral_sub (mint h hz 2) (mint h hz 0)] at he
  have hn : ν+1/2 ≠ 0 := by intro he; rw [he] at ha; exact lt_irrefl _ ha
  rw [one_div] at hn
  simpa [F, P, Complex.zero_cpow hn] using he

def A (ν z : ℂ) := Real.sqrt Real.pi * (z/2)^ν / Complex.Gamma (ν+1/2)

lemma ad (ν : ℂ) (hz : 0 < z.re) :
    HasDerivAt (A ν) (ν / z * A ν z) z := by
  have hp : z/2 ∈ Complex.slitPlane := by left; simpa using half_pos hz
  have hn : z ≠ 0 := by intro he; rw [he] at hz; exact lt_irrefl _ hz
  unfold A
  convert ((((hasDerivAt_id' z).div_const 2).cpow_const (c := ν) hp).const_mul
    (Real.sqrt Real.pi : ℂ)).div_const (Complex.Gamma (ν+1/2)) using 1
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hp), Complex.cpow_one]
  field_simp

lemma sol (ν z : ℂ) : laplaceSolution ν z = A ν z * F ν 0 z := by
  simp [laplaceSolution, A, F, M]

lemma sd (h : -1/2 < ν.re) (hz : 0 < z.re) :
    HasDerivAt (laplaceSolution ν) (ν / z * A ν z * F ν 0 z + A ν z * F ν 1 z) z := by
  rw [show laplaceSolution ν = A ν * F ν 0 from funext (sol ν)]
  exact (ad ν hz).mul (fd h hz 0)

end Laplace
open Laplace

theorem laplaceKernel_integrable (ν z : ℂ) (h : -1/2 < ν.re) (hz : 0 < z.re) :
    IntegrableOn (laplaceKernel ν z) (Ioi 1) := by
  rw [show laplaceKernel ν z = M ν 0 z by funext t; simp [M]]
  exact mint h hz 0

theorem laplaceSolution_holomorphic (ν z : ℂ) (h : -1/2 < ν.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (laplaceSolution ν) z := (sd h hz).differentiableAt

theorem laplaceSolution_equation (ν z : ℂ) (h : -1/2 < ν.re) (hz : 0 < z.re) :
    z ^ 2 * deriv (deriv (laplaceSolution ν)) z + z * deriv (laplaceSolution ν) z -
      (z ^ 2 + ν ^ 2) * laplaceSolution ν z = 0 := by
  have hn : z ≠ 0 := by intro he; rw [he] at hz; exact lt_irrefl _ hz
  have hd := ((((hasDerivAt_const z ν).div (hasDerivAt_id' z) hn).mul (ad ν hz)).mul
    (fd h hz 0)).add ((ad ν hz).mul (fd h hz 1))
  have he := hd.congr_of_eventuallyEq (f₁ := deriv (laplaceSolution ν)) (by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact (sd h hw).deriv)
  rw [he.deriv, (sd h hz).deriv, sol]
  simp only [Pi.mul_apply, Pi.div_apply, Nat.reduceAdd]
  field_simp
  linear_combination -z * A ν z * (feq h hz)

namespace Laplace
variable {ν : ℂ}

lemma big {f : ℂ → ℂ} {c : ℂ}
    (h : Tendsto (fun x : ℝ => ↑(Real.sqrt x * Real.exp x) * deriv f x) atTop (𝓝 c)) :
    (fun x : ℝ => deriv f x) =O[atTop] (fun x : ℝ => Real.exp (-x) / Real.sqrt x) := by
  refine isBigO_iff.mpr ⟨‖c‖+1, ?_⟩
  filter_upwards [h.norm.eventually (gt_mem_nhds (show ‖c‖ < ‖c‖ + 1 by linarith)),
    eventually_gt_atTop (0:ℝ)] with x hx hx'
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.exp (-x) / Real.sqrt x),
    Real.exp_neg]
  field_simp
  linarith

def B (ν : ℂ) (n : ℕ) (y u : ℝ) : ℂ :=
  (-(↑(u*y+1 : ℝ) : ℂ))^n * (Real.exp (-u) * (u : ℂ)^(ν-1/2) *
    (↑(u*y/2+1 : ℝ) : ℂ)^(ν-1/2))

lemma blim (h : -1/2 < ν.re) (n : ℕ) :
    Tendsto (fun x : ℝ => ∫ u in Ioi (0:ℝ), B ν n x⁻¹ u) atTop
      (𝓝 ((-1:ℂ)^n * Complex.Gamma (ν+1/2))) := by
  have ha : 0 < (ν+1/2).re := by simp; linarith
  have he : (-1:ℂ)^n * Complex.Gamma (ν+1/2) = ∫ u in Ioi (0:ℝ), B ν n 0 u := by
    rw [Complex.Gamma_eq_integral ha, Complex.GammaIntegral, ← integral_const_mul]
    simp only [B, mul_zero, zero_div, zero_add, Complex.ofReal_one, Complex.one_cpow,
      mul_one, show ν+1/2-1 = ν-1/2 by ring]
  rw [he]
  obtain ⟨k,hk⟩ := exists_nat_ge (ν - 1/2).re
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun x => by unfold B; fun_prop) ?_
    (weight _ _ one_pos (re_b h) (k+n)) ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    have hx' : 0 < x := by linarith
    have he : u*x⁻¹ ≤ u := mul_le_of_le_one_right hu.le (inv_le_one_of_one_le₀ hx)
    have hp : 0 < u*x⁻¹ := by positivity
    simp only [B, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < u*x⁻¹+1 by positivity), abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hu,
      Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < u*x⁻¹/2+1 by positivity),
      pow_add, neg_one_mul]
    calc
      _ ≤ (u+2)^n * (Real.exp (-u) * u ^ (ν-1/2).re * (u+2)^k) := by
        gcongr ?_ ^ n * (_ * ?_)
        · linarith
        · exact poly _ _ _ _ hk (by linarith) (by linarith)
      _ = _ := by ring
  · refine ae_of_all _ fun u => ?_
    have hc : ContinuousAt (fun y : ℝ => B ν n y u) 0 := by
      unfold B
      apply ContinuousAt.mul (by fun_prop)
      apply ContinuousAt.mul continuousAt_const
      exact ContinuousAt.cpow (by fun_prop) continuousAt_const (by simp [Complex.slitPlane])
    exact hc.tendsto.comp tendsto_inv_atTop_zero

lemma powers (ν : ℂ) (x u : ℝ) (hx : 0 < x) (hu : 0 < u) :
    ((x : ℂ)/2)^ν * ((↑(u*x⁻¹+1 : ℝ) : ℂ)^2-1)^(ν-1/2) =
    ↑(Real.sqrt (x/2)) * ((u : ℂ)^(ν-1/2) * (↑(u*x⁻¹/2+1 : ℝ) : ℂ)^(ν-1/2)) := by
  let t := u*x⁻¹+1
  have ht : 1 < t := by unfold t; exact lt_add_of_pos_left _ (by positivity)
  have ht' : 0 < t^2-1 := by nlinarith
  have he : x/2 * (t^2-1) = u * (u*x⁻¹/2+1) := by unfold t; field_simp; ring
  have hs : (↑(Real.sqrt (x/2)) : ℂ) = (↑(x/2 : ℝ) : ℂ)^(1/2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hs, ← Complex.mul_cpow_ofReal_nonneg hu.le (by positivity),
    ← Complex.ofReal_mul, ← he, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) ht'.le,
    ← mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast (by positivity : x/2 ≠ 0)),
    show (1:ℂ)/2+(ν-1/2) = ν by ring]
  unfold t
  push_cast
  rfl

lemma scalar (x : ℝ) (hx : 0 < x) :
    Real.sqrt x * Real.sqrt Real.pi * Real.sqrt (x/2) * x⁻¹ = Real.sqrt (Real.pi/2) := by
  rw [Real.sqrt_div hx.le, Real.sqrt_div Real.pi_pos.le]
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

lemma scale (ν : ℂ) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    ↑(Real.sqrt x * Real.exp x) * (A ν x * F ν n x) =
      (↑(Real.sqrt (Real.pi/2)) / Complex.Gamma (ν+1/2)) *
        ∫ u in Ioi (0:ℝ), B ν n x⁻¹ u := by
  have ht := integral_comp_mul_right_Ioi' (fun u => M ν n x (u+1)) 0 (inv_pos.mpr hx)
  rw [zero_mul] at ht
  rw [F, ← shift, integral_image_eq_integral_abs_deriv_smul (f' := fun _ => 1)
    measurableSet_Ioi (fun u _ => ((hasDerivAt_id' u).add_const 1).hasDerivWithinAt)
    (fun _ _ _ _ he => add_right_cancel he)]
  simp only [abs_one, one_smul]
  rw [← ht, Complex.real_smul]
  simp only [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  have he : Complex.exp (-(x : ℂ)*↑(u*x⁻¹+1 : ℝ)) =
      ↑(Real.exp (-u)) / ↑(Real.exp x) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1
    push_cast
    have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
    ring
  unfold A M laplaceKernel B
  dsimp only
  rw [he, Complex.ofReal_mul, ← scalar x hx]
  simp only [Complex.ofReal_mul]
  have hn : (↑(Real.exp x) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
  generalize Complex.Gamma (ν+1/2) = g
  simp only [div_eq_mul_inv]
  calc
    _ = ↑(Real.sqrt x) * ↑(Real.sqrt Real.pi) * g⁻¹ * ↑(x⁻¹) *
        (-(↑(u*x⁻¹+1 : ℝ) : ℂ))^n * ↑(Real.exp (-u)) *
        (((x : ℂ)/2)^ν * ((↑(u*x⁻¹+1 : ℝ) : ℂ)^2-1)^(ν-1/2)) *
        ((↑(Real.exp x) : ℂ) * (↑(Real.exp x) : ℂ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, powers ν x u hx hu]; ring

lemma flim (h : -1/2 < ν.re) (n : ℕ) :
    Tendsto (fun x : ℝ => ↑(Real.sqrt x * Real.exp x) * (A ν x * F ν n x)) atTop
      (𝓝 ((-1:ℂ)^n * ↑(Real.sqrt (Real.pi/2)))) := by
  have hn := Complex.Gamma_ne_zero_of_re_pos (s := ν+1/2) (by simp; linarith)
  have he := (blim h n).const_mul (↑(Real.sqrt (Real.pi/2)) / Complex.Gamma (ν+1/2))
  rw [show ↑(Real.sqrt (Real.pi/2)) / Complex.Gamma (ν+1/2) *
    ((-1:ℂ)^n * Complex.Gamma (ν+1/2)) = (-1:ℂ)^n * ↑(Real.sqrt (Real.pi/2)) by rw [div_mul_eq_mul_div, mul_left_comm, ← mul_assoc, mul_div_cancel_right₀ _ hn]] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (scale ν n x hx).symm

end Laplace

theorem laplaceSolution_decay (ν : ℂ) (h : -1/2 < ν.re) :
    laplaceDecay (laplaceSolution ν) := by
  constructor
  · simpa only [sol, pow_zero, one_mul] using flim h 0
  · have ht : Tendsto (fun x : ℝ => ν / (x : ℂ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul ν
    refine big (((ht.mul (flim h 0)).add (flim h 1)).congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [(sd h (z := x) hx).deriv]
    ring

namespace Cosh

lemma cosh_diff (t : ℝ) : Real.cosh t - 1 = 2 * Real.sinh (t/2)^2 := by
  have h := Real.cosh_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  linarith [Real.cosh_sq (t/2)]

lemma cosh_lower (t : ℝ) : t^2/2 ≤ Real.cosh t - 1 := by
  rw [← Real.cosh_abs, cosh_diff]
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ |t|/2 by positivity)
  nlinarith [sq_abs t, abs_nonneg t]

lemma cosh_lim (u : ℝ) :
    Tendsto (fun x : ℝ => x * (Real.cosh (u / Real.sqrt x) - 1)) atTop (𝓝 (u^2/2)) := by
  have hd := ((hasDerivAt_id' (0:ℝ)).const_mul u).div_const 2
  have hs := hd.sinh.tendsto_slope_zero
  simp only [mul_zero, zero_div, Real.sinh_zero, Real.cosh_zero, one_mul, mul_one,
    zero_add, sub_zero, smul_eq_mul] at hs
  have ht : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop |>.mono_right (nhdsGT_le_nhdsNE _)
  have he := ((hs.comp ht).pow 2).const_mul 2
  rw [show 2 * (u/2)^2 = u^2/2 by ring] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply, inv_inv, mul_pow, Real.sq_sqrt hx, cosh_diff,
    div_eq_mul_inv]
  ring

def scaledM (ν : ℂ) (n : ℕ) (x u : ℝ) :=
  (Real.exp x : ℂ) * m n (ν,x) (u / Real.sqrt x)

lemma scaledM_lim (ν : ℂ) (n : ℕ) (u : ℝ) :
    Tendsto (fun x => scaledM ν n x u) atTop
      (𝓝 ((-1:ℂ)^n * ↑(Real.exp (-(1/2)*u^2)))) := by
  have ht : Tendsto (fun x : ℝ => u / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h1 := (((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_cosh.continuousAt.tendsto.comp ht)).neg).pow n)
  have h2 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul ν).sub
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (cosh_lim u))
  have he := h1.mul (Complex.continuous_exp.continuousAt.tendsto.comp h2)
  simp only [Real.cosh_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_sub] at he
  rw [Complex.ofReal_exp, show (↑(-(1/2)*u^2 : ℝ) : ℂ) = -↑(u^2/2 : ℝ) by push_cast; ring]
  apply he.congr'
  refine Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply, scaledM, m, Complex.ofReal_exp]
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma scaledM_bound (ν : ℂ) (n : ℕ) (x u : ℝ) (hx : 1 ≤ x) :
    ‖scaledM ν n x u‖ ≤ Real.exp ((n + |ν.re|)^2) * Real.exp (-(1/4)*u^2) := by
  rw [scaledM, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (m_bound n (ν,x) _ x |ν.re| le_rfl le_rfl)
    (Real.exp_pos x).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hx' : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hu : |u / Real.sqrt x| ≤ |u| := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) hs
  have he := mul_le_mul_of_nonneg_left (cosh_lower (u / Real.sqrt x)) hx'.le
  rw [div_pow, Real.sq_sqrt hx'.le, show x * (u^2/x/2) = u^2/2 by field_simp] at he
  have hb : 0 ≤ (n:ℝ) + |ν.re| := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hu hb, sq_nonneg ((n:ℝ)+|ν.re| - |u|/2), sq_abs u]

lemma Llim (ν : ℂ) (n : ℕ) :
    Tendsto (fun x : ℝ => ↑(Real.sqrt x * Real.exp x) * (L n (ν,x) / 2)) atTop
      (𝓝 ((-1:ℂ)^n * ↑(Real.sqrt (Real.pi/2)))) := by
  have hi : Tendsto (fun x => ∫ u, scaledM ν n x u) atTop
      (𝓝 (∫ u : ℝ, (-1:ℂ)^n * ↑(Real.exp (-(1/2)*u^2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun x => by unfold scaledM m; fun_prop) ?_
      ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul
        (Real.exp ((n + |ν.re|)^2))) (ae_of_all _ (scaledM_lim ν n))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact ae_of_all _ fun u => scaledM_bound ν n x u hx
  have he : Real.sqrt (Real.pi / (1/2)) = 2 * Real.sqrt (Real.pi/2) := by
    rw [show Real.pi / (1/2) = 2^2 * (Real.pi/2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [integral_const_mul, integral_complex_ofReal, integral_gaussian, he,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hi
  have ht := hi.div_const (2:ℂ)
  rw [show (-1:ℂ)^n * (2 * ↑(Real.sqrt (Real.pi/2))) / 2 =
    (-1:ℂ)^n * ↑(Real.sqrt (Real.pi/2)) by ring] at ht
  apply ht.congr'
  refine Eventually.of_forall fun x => ?_
  unfold scaledM L
  dsimp only
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.real_smul, Complex.ofReal_mul]
  ring

end Cosh

theorem coshSolution_decay (ν : ℂ) : laplaceDecay (coshSolution ν) := by
  constructor
  · have ht := Cosh.Llim ν 0
    rw [pow_zero, one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Cosh.sol_eq ν x hx]
  · refine big ((Cosh.Llim ν 1).congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Cosh.sol_deriv ν x hx]

end JointExpansions.AN14
