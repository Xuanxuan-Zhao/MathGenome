import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Analytic.Basic

open Complex MeasureTheory
namespace JointExpansions.AN14.Specs

def beta_integral : Prop :=
  ∀ a b : ℂ, 0 < a.re → 0 < b.re →
    IntervalIntegrable (fun s : ℝ => (s : ℂ) ^ (a - 1) * (1 - (s : ℂ)) ^ (b - 1))
      volume 0 1 ∧
    Gamma a * Gamma b = Gamma (a + b) * betaIntegral a b

def beta_analytic : Prop :=
  ∀ p : ℂ × ℂ, 0 < p.1.re → 0 < p.2.re →
    AnalyticAt ℂ (fun q : ℂ × ℂ => betaIntegral q.1 q.2) p

def Gamma_positive_and_half : Prop :=
  (∀ x : ℝ, 0 < x → 0 < Real.Gamma x ∧ Gamma x = (Real.Gamma x : ℂ)) ∧
  Real.Gamma (1 / 2) = Real.sqrt Real.pi ∧
  Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ)

end JointExpansions.AN14.Specs
