import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_THETA_PRODUCT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_WEIERSTRASS

open scoped Real
open Specs.D12Complex.Ch22.WeierstrassSeries
namespace JointExpansions.AN14.Specs

/-- Equality on the complement of the poles, with full periods u,v. -/
def thetaWeierstrass : Prop :=
  ∀ u v : ℂ, u ≠ 0 → 0 < (v / u).im →
    let h := (π : ℂ) / u
    let f := theta1 (v / u)
    ∀ z : ℂ, z ∉ lattice u v →
      weierstrassP u v z = deriv (fun w => -h * deriv f (h*w) / f (h*w)) z +
        h^2 * deriv (deriv (deriv f)) 0 / (3 * deriv f 0)

end JointExpansions.AN14.Specs
