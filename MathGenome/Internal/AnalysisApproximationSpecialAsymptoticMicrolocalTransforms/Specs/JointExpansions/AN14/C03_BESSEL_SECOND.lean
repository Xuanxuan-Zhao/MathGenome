import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderRemoval
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeriesData

open Complex
open scoped Real ComplexConjugate
noncomputable section
namespace JointExpansions.AN14

def hankelH1 (ν z : ℂ) := besselJ ν z + I * besselY ν z
def hankelH2 (ν z : ℂ) := besselJ ν z - I * besselY ν z

namespace Specs

def bessel_second : Prop :=
  second_formula ∧ second_limits ∧ second_joint ∧ second_ode ∧ second_even ∧
  (∀ ν z : ℂ, z ∈ slitPlane →
    wronskian (besselJ ν) (besselY ν) z = 2 / (π * z) ∧
    wronskian (besselI ν) (besselK ν) z = -1 / z ∧
    wronskian (hankelH1 ν) (hankelH2 ν) z = -4 * I / (π * z)) ∧
  ∀ ν x : ℝ, 0 < x → conj (hankelH1 ν x) = hankelH2 ν x

end Specs
end JointExpansions.AN14
