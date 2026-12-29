import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_01

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace JointExpansions.AN16.Expected

def laplaceScaling : Prop := ∀ (f : ℝ → ℂ) (s : ℂ) (r : ℝ), 0 < r →
  LaplaceMem (s / r).re 1 f →
  LaplaceMem s.re 1 (fun t => f (r*t)) ∧
  laplace (fun t => f (r*t)) s = (r : ℂ)⁻¹ * laplace f (s / r)

def laplaceShift : Prop := ∀ (f : ℝ → ℂ) (s a : ℂ), LaplaceMem (s-a).re 1 f →
  LaplaceMem s.re 1 (fun t => Complex.exp (a*t) * f t) ∧
  laplace (fun t => Complex.exp (a*t) * f t) s = laplace f (s-a)

def laplaceDelay : Prop := ∀ (f : ℝ → ℂ) (s : ℂ) (d : ℝ), 0 ≤ d →
  LaplaceMem s.re 1 f →
  let g := (Ioi d).indicator (fun t => f (t-d))
  LaplaceMem s.re 1 g ∧ laplace g s = Complex.exp (-d*s) * laplace f s

def laplacePrimitive : Prop := ∀ (f : ℝ → ℂ) (c : ℝ), 0 < c → LaplaceMem c 1 f →
  let F := fun t => ∫ u in Ioo 0 t, f u
  LaplaceMem c 1 F ∧ laplaceNorm c 1 F ≤ ENNReal.ofReal c⁻¹ * laplaceNorm c 1 f ∧
  ∀ s : ℂ, s.re = c → laplace F s = laplace f s / s

end JointExpansions.AN16.Expected
