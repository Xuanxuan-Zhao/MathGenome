import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ComplexPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Complex.RealDeriv
open MeasureTheory Set Complex
namespace JointExpansions.AN16
private theorem mapInt {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : E →L[ℝ] H)
    {f : ℝ → E} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => L (f x)) volume a b :=
  ⟨L.integrable_comp h.1, L.integrable_comp h.2⟩

theorem complexPrimitive :
  ∀ {f : ℝ → ℂ} {a b c : ℝ}, IntervalIntegrable f volume a b → c ∈ uIcc a b →
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b ∧
    ContinuousOn (fun x => ∫ t in c..x, f t) (uIcc a b) ∧
    ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt (fun y => ∫ t in c..y, f t) (f x) x := by
  intro f a b c hf hc
  have part (L : ℂ →L[ℝ] ℝ) :
      AbsolutelyContinuousOnInterval (fun x => L (∫ t in c..x, f t)) a b := by
    apply ((mapInt L hf).absolutelyContinuousOnInterval_intervalIntegral hc).congr
    intro x hx
    exact L.intervalIntegral_comp_comm (hf.mono_set (uIcc_subset_uIcc hc hx))
  have hr := ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (part reCLM)
  have hi := ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (part imCLM)
  have ha : AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b := by
    apply (hr.add (hi.const_smul I)).congr
    intro x _
    let z := ∫ t in c..x, f t
    change (z.re : ℂ) + I * z.im = z
    rw [mul_comm, re_add_im]
  refine ⟨ha, ha.continuousOn, ?_⟩
  rw [ae_restrict_iff' measurableSet_uIcc]
  filter_upwards [hf.ae_hasDerivAt_integral] with x hx h
  exact hx h c hc

theorem complexFTC :
  ∀ {F : ℝ → ℂ} {a b : ℝ}, AbsolutelyContinuousOnInterval F a b →
    IntervalIntegrable (deriv F) volume a b ∧
    (∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt F (deriv F x) x) ∧
    (∫ t in a..b, deriv F t) = F b - F a := by
  intro F a b hF
  have hr := reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hF
  have hi := imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hF
  let r := reCLM ∘ F
  let i := imCLM ∘ F
  let D := fun x => ofRealCLM (deriv r x) + ofRealCLM (deriv i x) * I
  have hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt F (D x) x := by
    filter_upwards [hr.ae_differentiableAt, hi.ae_differentiableAt] with x hx hy h
    have e : (fun y => (r y : ℂ) + (i y : ℂ) * I) = F := funext fun y => re_add_im (F y)
    have H := (hx h).hasDerivAt.ofReal_comp.add ((hy h).hasDerivAt.ofReal_comp.mul_const I)
    change HasDerivAt (fun y => (r y : ℂ) + (i y : ℂ) * I) (D x) x at H
    rwa [e] at H
  have he : D =ᵐ[volume.restrict (uIoc a b)] deriv F := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hd] with x hx h
    exact (hx (uIoc_subset_uIcc h)).deriv.symm
  have hR := mapInt ofRealCLM hr.intervalIntegrable_deriv
  have hI := (mapInt ofRealCLM hi.intervalIntegrable_deriv).mul_const I
  refine ⟨(hR.add hI).congr_ae he, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_uIcc]
    filter_upwards [hd] with x hx h
    exact (hx h).differentiableAt.hasDerivAt
  · calc
      _ = ∫ t in a..b, D t := intervalIntegral.integral_congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mp he.symm)
      _ = _ := by
        unfold D r i
        rw [intervalIntegral.integral_add hR hI, intervalIntegral.integral_mul_const,
          ofRealCLM.intervalIntegral_comp_comm hr.intervalIntegrable_deriv,
          ofRealCLM.intervalIntegral_comp_comm hi.intervalIntegrable_deriv,
          hr.integral_deriv_eq_sub, hi.integral_deriv_eq_sub]
        simp only [Function.comp_apply, ofRealCLM_apply, reCLM_apply, imCLM_apply,
          ofReal_sub, sub_mul]
        rw [sub_add_sub_comm, re_add_im, re_add_im]

theorem complexIntegrationByParts :
  ∀ {F G f g : ℝ → ℂ} {a b : ℝ},
    AbsolutelyContinuousOnInterval F a b → AbsolutelyContinuousOnInterval G a b →
    (∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt F (f x) x) →
    (∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt G (g x) x) →
    (∫ t in a..b, G t * f t) = G b * F b - G a * F a - ∫ t in a..b, g t * F t := by
  intro F G f g a b hF hG hf hg
  have integr {H h : ℝ → ℂ} (ha : AbsolutelyContinuousOnInterval H a b)
      (hd : ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt H (h x) x) :
      IntervalIntegrable h volume a b := by
    apply (complexFTC ha).1.congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hd] with x hx
    exact hx.deriv
  have hp : AbsolutelyContinuousOnInterval (fun t => G t * F t) a b := hG.smul hF
  rw [eq_sub_iff_add_eq, ← intervalIntegral.integral_add
    ((integr hF hf).continuousOn_mul hG.continuousOn)
    ((integr hG hg).mul_continuousOn hF.continuousOn)]
  refine Eq.trans ?_ (complexFTC hp).2.2
  apply intervalIntegral.integral_congr_ae
  rw [← ae_restrict_iff' measurableSet_uIoc]
  apply ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc
  filter_upwards [hf, hg] with x hx hy
  exact (add_comm _ _).trans (hy.mul hx).deriv.symm

end JointExpansions.AN16
