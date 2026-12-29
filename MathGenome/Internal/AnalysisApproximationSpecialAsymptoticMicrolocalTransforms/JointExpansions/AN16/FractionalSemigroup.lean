import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FractionalSemigroup
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_GAMMA_MOMENT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C03_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C02_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set
namespace JointExpansions.AN16
open private fromKernel from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C03_01

def Result.fractionalKernel := AN16.fractionalKernel
def Result.fractionalIntegral := AN16.fractionalIntegral

private theorem kernelMoment {a : ℝ} (ha : 0 < a) (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun t : ℝ => Complex.exp (-s*t) * fractionalKernel a t) halfLine ∧
    laplace (fractionalKernel a) s = Complex.exp (-(a : ℂ) * Complex.log s) := by
  obtain ⟨_, hi, he⟩ := AN15.laplaceGammaMoment a ha s hs
  have hg : (Real.Gamma a : ℂ) ≠ 0 := by exact_mod_cast (Real.Gamma_pos_of_pos ha).ne'
  constructor
  · simpa only [fractionalKernel, mul_div_assoc, neg_mul, halfLine, IntegrableOn] using
      hi.div_const (Real.Gamma a : ℂ)
  · unfold laplace halfLine fractionalKernel
    simp_rw [← mul_div_assoc, neg_mul s]
    rw [integral_div, he, mul_comm, mul_div_cancel_right₀ _ hg]

theorem fractionalKernelLaw : Expected.fractionalKernelLaw := by
  intro c a hc ha
  obtain ⟨hi, he⟩ := kernelMoment ha c hc
  obtain ⟨hm, hn⟩ := fromKernel (s := (c : ℂ)) (f := fractionalKernel a) hi
  refine ⟨hm, hn.trans ?_, fun s hs => (kernelMoment ha s (hs.symm ▸ hc)).2⟩
  congr 1
  have hr : laplace (fractionalKernel a) c = ↑(c ^ (-a)) := by
    rw [he, Real.rpow_def_of_pos hc, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_log hc.le, mul_comm]
  calc
    _ = ∫ t : ℝ, (Complex.exp (-(c : ℂ)*t) * fractionalKernel a t).re ∂halfLine := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change 0 < t at ht
      rw [fractionalKernel, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, ← Complex.ofReal_div, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos ha).le)
    _ = c ^ (-a) := by
      change (∫ t : ℝ, RCLike.re (Complex.exp (-(c : ℂ)*t) * fractionalKernel a t) ∂halfLine) = _
      rw [integral_re hi]
      have e := congrArg Complex.re hr
      rw [Complex.ofReal_re] at e
      exact e

theorem fractionalIntegralLaw : Expected.fractionalIntegralLaw := by
  intro c a hc ha f hf
  obtain ⟨hk, hn, ht⟩ := fractionalKernelLaw c a hc ha
  obtain ⟨he, hm, hb, hl⟩ := (WeightedConv.laplaceLaw c (fractionalKernel a) f).2.1 hk hf
  rw [hn] at hb
  refine ⟨he, hm, hb, ?_⟩
  intro s hs
  have h : (c : ℂ) + Complex.I * s.im = s := by
    rw [← hs, mul_comm, Complex.re_add_im]
  have e := hl s.im
  rw [h, ht s hs] at e
  exact e

theorem fractionalSemigroup : Expected.fractionalSemigroup := by
  intro c a b hc ha hb f hf
  obtain ⟨_, hm, _, ht⟩ := fractionalIntegralLaw c b hc hb f hf
  obtain ⟨_, hm', _, ht'⟩ := fractionalIntegralLaw c a hc ha _ hm
  obtain ⟨_, hs, _, hu⟩ := fractionalIntegralLaw c (a+b) hc (add_pos ha hb) f hf
  apply ((absoluteLines c _).1 hm').2 _ hs
  funext τ
  have hr : ((c : ℂ) + Complex.I * τ).re = c := by simp
  unfold onLine
  rw [ht' _ hr, ht _ hr, hu _ hr, ← mul_assoc, ← Complex.exp_add,
    Complex.ofReal_add, neg_add, add_mul]

theorem fractionalOne : Expected.fractionalOne := by
  intro f t
  simp [fractionalIntegral, WeightedConv.causal, fractionalKernel, Real.Gamma_one]

theorem fractionalCongr : Expected.fractionalCongr := by
  intro a f g h
  funext t
  unfold fractionalIntegral WeightedConv.causal
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioi_self : Ioo 0 t ⊆ Ioi 0) h]
    with u hu
  rw [hu]

end JointExpansions.AN16
