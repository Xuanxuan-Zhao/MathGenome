import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.BernsteinShape
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalModulus
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Real.Sqrt

namespace JointExpansions.AN13.Expected
open Set

def bernsteinMean : Prop := ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, bernstein n id x = x

def bernsteinVariance : Prop := ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
  bernstein n (fun t => (t-x)^2) x = x*(1-x)/n

def bernsteinUniform : Prop := ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ), 1 ≤ n → ∀ f : ℝ → E, ContinuousOn f (Icc 0 1) →
    sSup ((fun x => ‖bernstein n f x - f x‖) '' Icc 0 1) ≤
      3/2 * intervalModulus 0 1 f (1 / Real.sqrt n)

def bernsteinSmooth : Prop := ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ), 1 ≤ n → ∀ f : ℝ → E, ContDiffOn ℝ 2 f (Icc 0 1) →
    ∀ x ∈ Icc (0 : ℝ) 1, ‖bernstein n f x - f x‖ ≤
      sSup ((fun t => ‖iteratedDerivWithin 2 f (Icc 0 1) t‖) '' Icc 0 1) * x * (1-x) / (2*n)

def bernsteinShape : Prop := increasing ∧ decreasing ∧ convex
end JointExpansions.AN13.Expected
