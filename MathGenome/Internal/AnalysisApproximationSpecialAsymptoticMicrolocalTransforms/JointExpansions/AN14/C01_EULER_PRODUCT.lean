import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_EULER_PRODUCT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GammaProduct
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Filter Complex Finset
open scoped Topology
namespace JointExpansions.AN14

private noncomputable def factor (k : ℕ) (z : ℂ) :=
  (1 + z / (k + 1 : ℂ)) * exp (-(z / (k + 1 : ℂ)))

private noncomputable def approxInv (n : ℕ) (z : ℂ) :=
  z * exp (Real.eulerMascheroniConstant * z) * ∏ k ∈ range n, factor k z

private lemma approxDiff (n : ℕ) : Differentiable ℂ (approxInv n) := by
  unfold approxInv factor
  fun_prop

private lemma factorBase {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) (k : ℕ) :
    1 + z / (k + 1 : ℂ) ≠ 0 := by
  have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  intro h
  field_simp at h
  apply hz (k+1)
  push_cast
  linear_combination h

private lemma factorLog {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) (k : ℕ) :
    logDeriv (factor k) z = ((k + 1 : ℂ) + z)⁻¹ - (k + 1 : ℂ)⁻¹ := by
  have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h := (hasDerivAt_id' z).div_const (k + 1 : ℂ)
  have hn : HasDerivAt (fun w : ℂ => -(w / (k + 1 : ℂ))) (-(1 / (k + 1 : ℂ))) z := h.neg
  unfold factor
  rw [logDeriv_fun_mul (f := fun w : ℂ => 1 + w / (k + 1 : ℂ))
    (g := fun w => exp (-(w / (k + 1 : ℂ)))) z (factorBase hz k) (exp_ne_zero _)
    (h.const_add 1).differentiableAt hn.cexp.differentiableAt,
    logDeriv_apply, logDeriv_apply, (h.const_add 1).deriv, hn.cexp.deriv,
    mul_div_cancel_left₀ _ (exp_ne_zero _)]
  rw [show 1 + z / (k + 1 : ℂ) = (k + 1 + z) / (k + 1 : ℂ) by field_simp,
    div_div_div_cancel_right₀ hk, one_div, one_div, sub_eq_add_neg]

private lemma approxLog {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) (n : ℕ) :
    logDeriv (approxInv n) z = z⁻¹ + Real.eulerMascheroniConstant +
      ∑ k ∈ range n, (((k + 1 : ℂ) + z)⁻¹ - (k + 1 : ℂ)⁻¹) := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hn (k : ℕ) (_ : k ∈ range n) : factor k z ≠ 0 :=
    mul_ne_zero (factorBase hz k) (exp_ne_zero _)
  have hd (k : ℕ) (_ : k ∈ range n) : DifferentiableAt ℂ (factor k) z := by
    unfold factor
    fun_prop
  have he := ((hasDerivAt_id' z).const_mul (Real.eulerMascheroniConstant : ℂ)).cexp
  unfold approxInv
  rw [logDeriv_fun_mul (f := fun w : ℂ => w * exp (Real.eulerMascheroniConstant * w))
    (g := fun w => ∏ k ∈ range n, factor k w) z
    (mul_ne_zero hz0 (exp_ne_zero _)) (prod_ne_zero_iff.mpr hn)
    (by fun_prop) (by unfold factor; fun_prop),
    logDeriv_fun_prod hn hd, logDeriv_fun_mul (f := fun w : ℂ => w)
    (g := fun w => exp (Real.eulerMascheroniConstant * w)) z hz0 (exp_ne_zero _)
    (by fun_prop) he.differentiableAt, logDeriv_id', logDeriv_apply, he.deriv,
    mul_div_cancel_left₀ _ (exp_ne_zero _), mul_one, one_div]
  simp_rw [factorLog hz]

private lemma approxLimit {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    Tendsto (fun n => -logDeriv (approxInv n) z) atTop (𝓝 (digamma z)) := by
  have hu : TendstoLocallyUniformlyOn approxInv (fun w => (Gamma w)⁻¹) atTop Set.univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
      (fun K _ hc => Gamma_product K hc)
  have hd := hu.deriv (Eventually.of_forall fun n => (approxDiff n).differentiableOn) isOpen_univ
  have h := ((hd.tendsto_at (Set.mem_univ z)).div (hu.tendsto_at (Set.mem_univ z))
    (inv_ne_zero (Gamma_ne_zero hz))).neg
  have he : -logDeriv (fun w => (Gamma w)⁻¹) z = digamma z := by
    simp_rw [← one_div]
    rw [logDeriv_fun_div (f := fun _ => (1 : ℂ)) (g := Gamma) z one_ne_zero
      (Gamma_ne_zero hz) (by fun_prop) (differentiableAt_Gamma _ hz), logDeriv_const]
    simp [digamma_def]
  rw [← he]
  exact h

theorem eulerProductDigamma : Specs.eulerProductDigamma := by
  refine ⟨harmonic_limit, GammaSeq_uniformOn_compact, Gamma_product, ?_, digamma_one⟩
  intro z hz
  refine ⟨?_, digamma_apply_add_one z hz⟩
  have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
  have h := (approxLimit hz).add ((tendsto_add_atTop_iff_nat 1).mpr ht)
  rw [add_zero] at h
  rw [← tendsto_add_atTop_iff_nat 1]
  apply h.congr'
  filter_upwards with n
  simp only [approxLog hz, sum_sub_distrib, Nat.cast_add, Nat.cast_one]
  rw [sum_range_succ, sum_range_succ' (fun k : ℕ => ((k : ℂ) + z)⁻¹)]
  push_cast
  ring

end JointExpansions.AN14
