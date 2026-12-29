import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CoshSolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace JointExpansions.AN14
namespace Cosh

def m (n : ℕ) (p : ℂ × ℂ) (t : ℝ) :=
  (-(Real.cosh t : ℂ)) ^ n * Complex.exp (p.1 * t - p.2 * Real.cosh t)

def L (n : ℕ) (p : ℂ × ℂ) := ∫ t, m n p t

def D (t : ℝ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  (t : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ -
    (Real.cosh t : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ

lemma D_bound (t : ℝ) : ‖D t‖ ≤ 2 * Real.exp |t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(t : ℂ) * x.1 - (Real.cosh t : ℂ) * x.2‖ ≤ _
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have hc : Real.cosh t ≤ Real.exp |t| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]
  rw [two_mul, add_mul]
  exact add_le_add (mul_le_mul ht (norm_fst_le x) (norm_nonneg _) (by positivity))
    (mul_le_mul hc (norm_snd_le x) (norm_nonneg _) (by positivity))

lemma decay (a b : ℝ) (ha : 0 < a) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t, Real.exp (b * |t| - a * Real.cosh t) ≤ g t := by
  let c := (b+1)^2 / a
  refine ⟨fun t => Real.exp c * Real.exp (-|t|), ?_, fun t => ?_⟩
  · apply Integrable.const_mul
    rw [← integrableOn_univ, ← (show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
    apply IntegrableOn.union
    · exact (integrableOn_exp_Iic 0).congr_fun (fun t ht => by
        simp [abs_of_nonpos (show t ≤ 0 from ht)]) measurableSet_Iic
    · exact (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht => by
        simp [abs_of_pos (show 0 < t from ht)]) measurableSet_Ioi
  · dsimp only; rw [← Real.exp_add, Real.exp_le_exp]
    have hc : |t|^2 / 4 ≤ Real.cosh t := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.quadratic_le_exp_of_nonneg (abs_nonneg t), abs_nonneg t,
        Real.exp_pos (-|t|)]
    have he : c * a = (b+1)^2 := div_mul_cancel₀ _ ha.ne'
    apply le_of_mul_le_mul_right _ ha
    nlinarith [sq_nonneg (a * |t| / 2 - (b+1)), mul_le_mul_of_nonneg_left hc (sq_nonneg a)]

lemma m_bound (n : ℕ) (p : ℂ × ℂ) (t a b : ℝ) (ha : a ≤ p.2.re) (hb : |p.1.re| ≤ b) :
    ‖m n p t‖ ≤ Real.exp ((n + b) * |t| - a * Real.cosh t) := by
  simp only [m, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _), Complex.norm_exp, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hc : Real.cosh t ≤ Real.exp |t| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.cosh_pos _).le hc n)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have h : p.1.re * t ≤ b * |t| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg t))
  nlinarith [mul_le_mul_of_nonneg_right ha (Real.cosh_pos t).le]

lemma mint (n : ℕ) (p : ℂ × ℂ) (hp : 0 < p.2.re) : Integrable (m n p) := by
  obtain ⟨g,hg,h⟩ := decay _ (n + |p.1.re|) hp
  exact hg.mono' (by unfold m; fun_prop) (ae_of_all _ fun t =>
    (m_bound n p t _ _ le_rfl le_rfl).trans (h t))

def dm (n : ℕ) (p : ℂ × ℂ) (t : ℝ) := m n p t • D t

lemma L_diff (n : ℕ) (p : ℂ × ℂ) (hp : 0 < p.2.re) :
    Integrable (dm n p) ∧ HasFDerivAt (L n) (∫ t, dm n p t) p := by
  let a := p.2.re / 2
  let b := |p.1.re| + 1
  let s := {q : ℂ × ℂ | a < q.2.re ∧ |q.1.re| < b}
  have hs : s ∈ 𝓝 p := by
    apply Filter.inter_mem
    · exact (continuousAt_const.eventually_lt (by fun_prop : ContinuousAt
        (fun q : ℂ × ℂ => q.2.re) p) (by dsimp [a]; linarith))
    · exact (show ContinuousAt (fun q : ℂ × ℂ => |q.1.re|) p by fun_prop).eventually_lt
        continuousAt_const (by dsimp [b]; linarith)
  obtain ⟨g,hg,h⟩ := decay a (n + b + 1) (half_pos hp)
  have hb : ∀ᵐ t : ℝ, ∀ q ∈ s, ‖dm n q t‖ ≤ 2 * g t := by
    refine ae_of_all _ fun t q hq => ?_
    rw [dm, norm_smul]
    refine (mul_le_mul (m_bound n q t a b hq.1.le hq.2.le) (D_bound t)
      (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    convert h t using 2
    ring
  have hmeas : AEStronglyMeasurable (dm n p) volume := by unfold dm m D; fun_prop
  have hi := hg.const_mul (2 : ℝ)
  refine ⟨hi.mono' hmeas (hb.mono fun _ ht => ht p (mem_of_mem_nhds hs)), ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := m n) (F' := dm n) hs
    (Eventually.of_forall fun q => by unfold m; fun_prop) (mint n p hp) hmeas hb hi ?_
  refine ae_of_all _ fun t q _ => ?_
  unfold dm m D
  rw [mul_smul]
  exact (((hasFDerivAt_fst.mul_const (t : ℂ)).sub
    (hasFDerivAt_snd.mul_const (Real.cosh t : ℂ))).cexp.const_mul _)

lemma L_deriv (n : ℕ) (ν z : ℂ) (hz : 0 < z.re) :
    HasDerivAt (fun w => L n (ν,w)) (L (n+1) (ν,z)) z := by
  obtain ⟨hi,hd⟩ := L_diff n (ν,z) hz
  have he := hd.comp_hasDerivAt z ((hasDerivAt_const z ν).prodMk (hasDerivAt_id' z))
  rw [ContinuousLinearMap.integral_apply hi] at he
  convert he using 1 <;> try rfl
  unfold L
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change m (n+1) (ν,z) t = m n (ν,z) t * ((t : ℂ) * 0 - (Real.cosh t : ℂ) * 1)
  unfold m
  rw [pow_succ]
  ring

lemma symm_m (ν z : ℂ) (t : ℝ) :
    coshKernel ν z t = (m 0 (ν,z) t + m 0 (ν,z) (-t)) / 2 := by
  simp only [coshKernel, m, pow_zero, one_mul, Real.cosh_neg, Complex.ofReal_neg,
    Complex.cosh, sub_eq_add_neg, neg_mul, mul_neg, Complex.exp_add]
  ring

lemma sol_eq (ν z : ℂ) (hz : 0 < z.re) : coshSolution ν z = L 0 (ν,z) / 2 := by
  have hi := mint 0 (ν,z) hz
  unfold coshSolution L
  simp_rw [symm_m]
  rw [integral_div, integral_add hi.integrableOn hi.comp_neg.integrableOn,
    integral_comp_neg_Ioi, neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi hi]

end Cosh
open Cosh

theorem coshKernel_integrable (ν z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (coshKernel ν z) (Ioi 0) := by
  have hi := mint 0 (ν,z) hz
  rw [show coshKernel ν z = _ from funext (symm_m ν z)]
  exact ((hi.add hi.comp_neg).div_const _).integrableOn

theorem coshSolution_even (ν z : ℂ) : coshSolution (-ν) z = coshSolution ν z := by
  simp [coshSolution, coshKernel]

theorem coshSolution_holomorphic (ν z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => coshSolution p.1 p.2) (ν, z) := by
  apply ((L_diff 0 (ν,z) hz).2.const_mul (2 : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt (fun q : ℂ × ℂ => q.2.re) (ν,z) by fun_prop).eventually
    (lt_mem_nhds hz)] with p hp
  exact (sol_eq _ _ hp).trans (div_eq_inv_mul _ _)

namespace Cosh

def prim (ν z : ℂ) (t : ℝ) :=
  (-z * Real.sinh t - ν) * m 0 (ν,z) t

lemma prim_int (ν z : ℂ) (hz : 0 < z.re) : Integrable (prim ν z) := by
  have hi : Integrable (fun t => (Real.sinh t : ℂ) * m 0 (ν,z) t) := by
    refine (mint 1 (ν,z) hz).mono (by unfold m; fun_prop) (ae_of_all _ fun t => ?_)
    simp only [m, pow_one, pow_zero, one_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [abs_of_pos (Real.cosh_pos _), abs_le]
    constructor <;> linarith [Real.cosh_add_sinh t, Real.cosh_sub_sinh t,
      Real.exp_pos t, Real.exp_pos (-t)]
  unfold prim; simp only [ sub_mul, mul_assoc]
  exact (hi.const_mul (-z)).sub ((mint 0 (ν,z) hz).const_mul ν)

lemma prim_deriv (ν z : ℂ) (t : ℝ) :
    HasDerivAt (prim ν z)
      (z^2 * m 2 (ν,z) t + z * m 1 (ν,z) t - (z^2 + ν^2) * m 0 (ν,z) t) t := by
  have h := (((Real.hasDerivAt_sinh t).ofReal_comp.const_mul (-z)).sub_const ν).mul
    ((((hasDerivAt_id' t).ofReal_comp.const_mul ν).sub
      ((Real.hasDerivAt_cosh t).ofReal_comp.const_mul z)).cexp)
  unfold prim; simp only [ m, pow_zero, one_mul]
  convert h using 1
  have he : (Real.cosh t : ℂ)^2 = (Real.sinh t : ℂ)^2 + 1 := by
    exact_mod_cast Real.cosh_sq t
  simp only [Complex.ofReal_one, pow_one, neg_sq, he, Pi.sub_apply]
  ring

lemma L_eqn (ν z : ℂ) (hz : 0 < z.re) :
    z^2 * L 2 (ν,z) + z * L 1 (ν,z) - (z^2 + ν^2) * L 0 (ν,z) = 0 := by
  have ha := (mint 2 (ν,z) hz).const_mul (z^2)
  have hb := (mint 1 (ν,z) hz).const_mul z
  have hc := (mint 0 (ν,z) hz).const_mul (z^2 + ν^2)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (prim_deriv ν z)
    ((ha.add hb).sub hc) (prim_int ν z hz)
  have hab : Integrable (fun t => z^2 * m 2 (ν,z) t + z * m 1 (ν,z) t) := ha.add hb
  rw [integral_sub hab hc, integral_add ha hb, integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  exact h

lemma sol_deriv (ν z : ℂ) (hz : 0 < z.re) :
    deriv (coshSolution ν) z = L 1 (ν,z) / 2 := by
  apply HasDerivAt.deriv
  apply ((L_deriv 0 ν z hz).div_const 2).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  exact sol_eq ν w hw

end Cosh

theorem coshSolution_equation (ν z : ℂ) (hz : 0 < z.re) :
    z ^ 2 * deriv (deriv (coshSolution ν)) z + z * deriv (coshSolution ν) z -
      (z ^ 2 + ν ^ 2) * coshSolution ν z = 0 := by
  have he : deriv (deriv (coshSolution ν)) z = L 2 (ν,z) / 2 := by
    apply HasDerivAt.deriv
    apply ((L_deriv 1 ν z hz).div_const 2).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact sol_deriv ν w hw
  rw [he, sol_deriv ν z hz, sol_eq ν z hz]
  linear_combination (L_eqn ν z hz) / 2

namespace Cosh

def G (ν x t : ℝ) := Real.exp (ν*t - Real.exp t - x^2 / 4 * Real.exp (-t))

lemma gamma_change (ν : ℝ) :
    G ν 0 = fun t => Real.exp t • (Real.exp (-Real.exp t) * Real.exp t ^ (ν - 1)) := by
  funext t
  simp only [G, zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, sub_zero, smul_eq_mul,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  congr 1
  ring

lemma G_limit (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun x => ∫ t, G ν x t) (𝓝[>] 0) (𝓝 (Real.Gamma ν)) := by
  have hi : Integrable (G ν 0) := by
    rw [gamma_change]
    exact (integrable_comp_exp _).mpr (Real.GammaIntegral_convergent hν)
  have he : Real.Gamma ν = ∫ t, G ν 0 t := by
    rw [Real.Gamma_eq_integral hν, gamma_change]
    exact (integral_comp_exp _).symm
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (G ν 0)
    (.of_forall fun x => by unfold G; fun_prop) (.of_forall fun x => ae_of_all _ fun t => ?_)
    hi (ae_of_all _ fun t => ?_)
  · unfold G
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, sub_zero]
    exact sub_le_self _ (by positivity)
  · exact (show Continuous (fun x => G ν x t) by unfold G; fun_prop).continuousWithinAt

lemma shift (ν x t : ℝ) (hx : 0 < x) :
    x ^ ν * Real.exp (ν * (t + (Real.log 2 - Real.log x)) -
      x * Real.cosh (t + (Real.log 2 - Real.log x))) = 2 ^ ν * G ν x t := by
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    G, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.cosh_eq, neg_add, neg_sub, Real.exp_add, Real.exp_add,
    Real.exp_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  field_simp
  ring

lemma scaled (ν x : ℝ) (hx : 0 < x) :
    ↑(x ^ ν : ℝ) * coshSolution ν x =
      ↑((2 : ℝ) ^ (ν - 1) * ∫ t, G ν x t) := by
  rw [sol_eq _ _ (by simpa using hx), L,
    ← integral_add_right_eq_self (m 0 (ν,x)) (Real.log 2 - Real.log x),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one,
    div_mul_eq_mul_div, Complex.ofReal_div, Complex.ofReal_ofNat, ← mul_div_assoc]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [← shift ν x t hx]
  simp only [m, pow_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_sub]

end Cosh

theorem coshSolution_limit (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun x : ℝ => ↑(x ^ ν : ℝ) * coshSolution ν x) (𝓝[>] 0)
      (𝓝 (↑((2 : ℝ) ^ (ν - 1) * Real.Gamma ν) : ℂ)) := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((G_limit ν hν).const_mul ((2 : ℝ) ^ (ν - 1)))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (scaled ν x hx).symm

end JointExpansions.AN14
