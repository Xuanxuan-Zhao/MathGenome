import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS_BASES

noncomputable section
open Complex Filter Topology
namespace JointExpansions.AN14

def gaussConnectionSum (a b c w : ℂ) : ℂ :=
  let d := c-a-b
  Gamma c * Gamma d / (Gamma (c-a) * Gamma (c-b)) * gaussF a b (1-d) w +
  Gamma c * Gamma (-d) / (Gamma a * Gamma b) *
    (principalPower w d * gaussF (c-a) (c-b) (1+d) w)

namespace Specs

def gaussConnection : Prop :=
  ∀ a b c : ℂ, allowed c → (∀ n : ℤ, c-a-b ≠ n) →
    ∀ w : ℂ, ‖w‖ < 1 → w ∈ slitPlane →
      gaussF a b c (1-w) = gaussConnectionSum a b c w

def gaussConnection_removable : Prop :=
  ∀ a b c : ℂ, allowed c → (∃ n : ℤ, c-a-b = n) →
    ∀ w : ℂ, ‖w‖ < 1 → w ∈ slitPlane →
      (∀ᶠ q in 𝓝 (a,b,c), DifferentiableAt ℂ (fun p : GaussParam => gaussF p.1 p.2.1 p.2.2 (1-w)) q) ∧
      (fun p : GaussParam => gaussConnectionSum p.1 p.2.1 p.2.2 w) =ᶠ[
        𝓝[{p : GaussParam | ∀ n : ℤ, p.2.2-p.1-p.2.1 ≠ n}] (a,b,c)]
        (fun p => gaussF p.1 p.2.1 p.2.2 (1-w))

end Specs
end JointExpansions.AN14
