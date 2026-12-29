import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open MeasureTheory Filter Set
open scoped Topology
namespace JointExpansions.AN14

noncomputable def coshKernel (ν z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z * Real.cosh t) * Complex.cosh (ν * t)

noncomputable def coshSolution (ν z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), coshKernel ν z t

namespace Specs

def coshKernel_integrable : Prop :=
  ∀ ν z : ℂ, 0 < z.re → IntegrableOn (coshKernel ν z) (Ioi 0)

def coshSolution_holomorphic : Prop :=
  ∀ ν z : ℂ, 0 < z.re →
    DifferentiableAt ℂ (fun p : ℂ × ℂ => coshSolution p.1 p.2) (ν, z)

def coshSolution_even : Prop :=
  ∀ ν z : ℂ, coshSolution (-ν) z = coshSolution ν z

def coshSolution_equation : Prop :=
  ∀ ν z : ℂ, 0 < z.re →
    z ^ 2 * deriv (deriv (coshSolution ν)) z + z * deriv (coshSolution ν) z -
      (z ^ 2 + ν ^ 2) * coshSolution ν z = 0

def coshSolution_limit : Prop :=
  ∀ ν : ℝ, 0 < ν →
    Tendsto (fun x : ℝ => ↑(x ^ ν : ℝ) * coshSolution ν x) (𝓝[>] 0)
      (𝓝 (↑((2 : ℝ) ^ (ν - 1) * Real.Gamma ν) : ℂ))

end Specs
end JointExpansions.AN14
