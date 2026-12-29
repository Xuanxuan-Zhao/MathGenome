import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_BETA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Complex MeasureTheory
namespace JointExpansions.AN14

theorem beta_integral (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    IntervalIntegrable (fun s : ℝ => (s : ℂ) ^ (a - 1) * (1 - (s : ℂ)) ^ (b - 1))
      volume 0 1 ∧
    Gamma a * Gamma b = Gamma (a + b) * betaIntegral a b :=
  ⟨betaIntegral_convergent ha hb, Gamma_mul_Gamma_eq_betaIntegral ha hb⟩

theorem beta_analytic (p : ℂ × ℂ) (ha : 0 < p.1.re) (hb : 0 < p.2.re) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => betaIntegral q.1 q.2) p := by
  have hs : 0 < (p.1 + p.2).re := add_pos ha hb
  have h₁ : AnalyticAt ℂ (@Prod.fst ℂ ℂ) p := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p
  have h₂ : AnalyticAt ℂ (@Prod.snd ℂ ℂ) p := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p
  have hnum := ((Gamma_halfPlane _ ha).2.1.comp h₁).mul
    ((Gamma_halfPlane _ hb).2.1.comp h₂)
  have hden := (Gamma_halfPlane _ hs).2.1.comp (f := fun q : ℂ × ℂ => q.1 + q.2) (h₁.add h₂)
  apply (hnum.div hden (Gamma_ne_zero_of_re_pos hs)).congr
  filter_upwards [(continuous_re.comp continuous_fst).continuousAt.eventually
    (lt_mem_nhds ha), (continuous_re.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds hb)] with q hq₁ hq₂
  exact (betaIntegral_eq_Gamma_mul_div q.1 q.2 hq₁ hq₂).symm

theorem Gamma_positive_and_half :
    (∀ x : ℝ, 0 < x → 0 < Real.Gamma x ∧ Gamma x = (Real.Gamma x : ℂ)) ∧
    Real.Gamma (1 / 2) = Real.sqrt Real.pi ∧
    Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
  refine ⟨fun x hx => ⟨Real.Gamma_pos_of_pos hx, Gamma_normalization.2.1 x⟩,
    Real.Gamma_one_half_eq, ?_⟩
  rw [← Real.Gamma_one_half_eq, ← Gamma_ofReal]
  norm_num

end JointExpansions.AN14
