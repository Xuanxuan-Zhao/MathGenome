import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CoshSolution

open MeasureTheory Filter Set Asymptotics
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

def laplaceKernel (ν z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z * t) * ((t : ℂ)^2 - 1) ^ (ν - 1/2)

def laplaceSolution (ν z : ℂ) : ℂ :=
  Real.sqrt Real.pi * (z/2)^ν / Complex.Gamma (ν + 1/2) *
    ∫ t in Ioi (1 : ℝ), laplaceKernel ν z t

def laplaceDecay (f : ℂ → ℂ) : Prop :=
  Tendsto (fun x : ℝ => ↑(Real.sqrt x * Real.exp x) * f x) atTop
    (𝓝 (↑(Real.sqrt (Real.pi/2)) : ℂ)) ∧
  (fun x : ℝ => deriv f x) =O[atTop] (fun x : ℝ => Real.exp (-x) / Real.sqrt x)

namespace Specs

def laplaceKernel_integrable : Prop :=
  ∀ ν z : ℂ, -1/2 < ν.re → 0 < z.re → IntegrableOn (laplaceKernel ν z) (Ioi 1)

def laplaceSolution_holomorphic : Prop :=
  ∀ ν z : ℂ, -1/2 < ν.re → 0 < z.re → DifferentiableAt ℂ (laplaceSolution ν) z

def laplaceSolution_equation : Prop :=
  ∀ ν z : ℂ, -1/2 < ν.re → 0 < z.re →
    z ^ 2 * deriv (deriv (laplaceSolution ν)) z + z * deriv (laplaceSolution ν) z -
      (z ^ 2 + ν ^ 2) * laplaceSolution ν z = 0

def laplaceSolution_decay : Prop :=
  ∀ ν : ℂ, -1/2 < ν.re → laplaceDecay (laplaceSolution ν)

def coshSolution_decay : Prop :=
  ∀ ν : ℂ, laplaceDecay (coshSolution ν)

end Specs
end JointExpansions.AN14
