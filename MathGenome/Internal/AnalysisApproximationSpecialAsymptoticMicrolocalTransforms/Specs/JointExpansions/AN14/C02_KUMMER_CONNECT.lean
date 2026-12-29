import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.KummerRight

noncomputable section
open Complex Filter Topology
namespace JointExpansions.AN14

def kummerConnectionSum (a b z : ℂ) : ℂ :=
  Gamma (1-b) / Gamma (1+a-b) * kummerM a b z +
  Gamma (b-1) / Gamma a * z ^ (1-b) * kummerM (1+a-b) (2-b) z

namespace Specs

def kummer_connection_slit : Prop :=
  kummer_connection_right ∧ kummer_wronskian_right ∧
  ∀ a : ℂ, 0 < a.re → ∃ U : ℂ → ℂ → ℂ,
    (∀ b z : ℂ, 0 < z.re → U b z = tricomiU a b z) ∧
    (∀ b, AnalyticOnNhd ℂ (U b) slitPlane) ∧
    (∀ z ∈ slitPlane, Differentiable ℂ (fun b => U b z)) ∧
    (∀ n : ℤ, ∀ z ∈ slitPlane,
      Tendsto (fun b => kummerConnectionSum a b z) (𝓝[≠] (n : ℂ)) (𝓝 (U n z))) ∧
    ∀ b : ℂ, (∀ n : ℤ, b ≠ n) → ∀ z ∈ slitPlane,
      U b z = kummerConnectionSum a b z ∧
      wronskian (kummerM a b) (U b) z = -Gamma b * exp z * z ^ (-b) / Gamma a

end Specs
end JointExpansions.AN14
