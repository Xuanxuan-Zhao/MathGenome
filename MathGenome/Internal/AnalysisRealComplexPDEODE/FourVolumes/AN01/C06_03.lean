import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C06_03

open Set SingleVariableAnalysis

namespace FourVolumes.AN01

theorem uniform_convergence_of_derivatives :
  ∀ (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (a b x₀ : ℝ),
    a < b → x₀ ∈ Icc a b →
    (∀ n, ContinuousOn (F n) (Icc a b)) →
    (∀ n, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (F n) x) →
    (∃ L : ℝ, RealSequenceConverges (fun n => F n x₀) L) →
    RealUniformConverges (fun n (x : Ioo a b) => deriv (F n) x) (fun x => g x) →
    ∃ f : ℝ → ℝ,
      RealUniformConverges (fun n (x : Icc a b) => F n x) (fun x => f x) ∧
      ContinuousOn f (Icc a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt f (g x) x :=
  SingleVariableAnalysis.real_uniform_convergence_of_derivatives

theorem termwise_differentiation :
  ∀ (u : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (a b x₀ : ℝ),
    a < b → x₀ ∈ Icc a b →
    (∀ n, ContinuousOn (u n) (Icc a b)) →
    (∀ n, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (u n) x) →
    RealSeriesConverges (fun n => u n x₀) →
    RealFunctionSeriesUniformHasSum
      (fun n (x : Ioo a b) => deriv (u n) x) (fun x => g x) →
    ∃ f : ℝ → ℝ,
      RealFunctionSeriesUniformHasSum (fun n (x : Icc a b) => u n x) (fun x => f x) ∧
      ContinuousOn f (Icc a b) ∧
      (∀ x ∈ Icc a b, RealSeriesHasSum (fun n => u n x) (f x)) ∧
      ∀ x ∈ Ioo a b, HasDerivAt f (g x) x ∧
        RealSeriesHasSum (fun n => deriv (u n) x) (g x) :=
  SingleVariableAnalysis.real_termwise_differentiation

end FourVolumes.AN01
