import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_04

open MeasureTheory Set
noncomputable section
namespace JointExpansions.AN16

def odeKernel (a t : ℝ) : ℂ := Complex.exp (-(a : ℂ) * t)

def SolvesCausal (a : ℝ) (f : ℝ → ℂ) (y₀ : ℂ) (y : ℝ → ℂ) : Prop :=
  y 0 = y₀ ∧ InitialDerivative y (fun t => f t - a * y t)

def Expected.causalODE : Prop :=
  ∀ (a c : ℝ) (f : ℝ → ℂ) (y₀ : ℂ), 0 < c+a → LaplaceMem c 1 f →
    ∃ y : ℝ → ℂ, SolvesCausal a f y₀ y ∧
      (∀ z, SolvesCausal a f y₀ z → EqOn z y (Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → y t = y₀ * odeKernel a t + WeightedConv.causal (odeKernel a) f t) ∧
      LaplaceMem c 1 y ∧ LaplaceMem c 1 (deriv y) ∧
      (laplaceNorm c 1 y).toReal ≤ (‖y₀‖ + (laplaceNorm c 1 f).toReal) / (c+a) ∧
      ∀ s : ℂ, s.re = c → laplace y s = (y₀ + laplace f s) / (s+a) ∧
        (y₀ = 0 → laplace y s = (1 / (s+a)) * laplace f s)

end JointExpansions.AN16
