import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Complex
namespace JointExpansions.AN14

def ferrersFactor (μ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Real.log ((1+x)/(1-x)) * (μ/2))

def ferrersP (ν μ : ℂ) (x : ℝ) : ℂ :=
  ferrersFactor μ x * regularizedGaussSeries (-ν) (ν+1) (1-μ) (((1-x)/2 : ℝ) : ℂ)

namespace Specs

def ferrersP_series : Prop := ∀ (ν μ : ℂ) (x : ℝ), x ∈ Set.Ioo (-1) 1 →
  let t := (1-x)/2
  HasSum (fun k : ℕ => Complex.exp (Real.log ((1-t)/t) * (μ/2)) *
    (regGaussCoeff (-ν) (ν+1) (1-μ) k * (t : ℂ)^k)) (ferrersP ν μ x)

def ferrersP_holomorphic : Prop := ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
  Differentiable ℂ (fun p : ℂ × ℂ => ferrersP p.1 p.2 x)

def ferrersP_equation : Prop := ∀ (ν μ : ℂ) (x : ℝ), x ∈ Set.Ioo (-1) 1 →
  let y := ferrersP ν μ
  DifferentiableAt ℝ y x ∧
  HasDerivAt (fun u : ℝ => (1 - (u : ℂ)^2) * deriv y u)
    (-(ν*(ν+1) - μ^2/(1 - (x : ℂ)^2)) * y x) x

end Specs
end JointExpansions.AN14
