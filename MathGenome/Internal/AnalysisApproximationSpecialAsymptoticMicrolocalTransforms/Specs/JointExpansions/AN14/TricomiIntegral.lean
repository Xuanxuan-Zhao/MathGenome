import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_GAMMA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_REFLECTION

open MeasureTheory Set Filter Complex
open scoped Topology
namespace JointExpansions.AN14

noncomputable def tricomiKernel (a b z : ℂ) (t : ℝ) : ℂ :=
  exp (-z * t) * (t : ℂ) ^ (a - 1) * ((1+t : ℝ) : ℂ) ^ (b-a-1)

noncomputable def tricomiU (a b z : ℂ) : ℂ :=
  (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), tricomiKernel a b z t

namespace Specs
def tricomi_integrable : Prop :=
  ∀ a b z : ℂ, 0 < a.re → 0 < z.re → IntegrableOn (tricomiKernel a b z) (Ioi 0)

def tricomi_holomorphic : Prop :=
  ∀ a b z : ℂ, 0 < a.re → 0 < z.re →
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => tricomiU p.1 p.2.1 p.2.2) (a,b,z)

def tricomi_equation : Prop :=
  ∀ a b z : ℂ, 0 < a.re → 0 < z.re →
    z * deriv (deriv (tricomiU a b)) z + (b-z) * deriv (tricomiU a b) z -
      a * tricomiU a b z = 0

def tricomi_normalization : Prop :=
  ∀ a b : ℂ, 0 < a.re →
    Tendsto (fun x : ℝ => (x : ℂ) ^ a * tricomiU a b x) atTop (𝓝 1)
end Specs
end JointExpansions.AN14
