import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_KUMMER

open Complex
namespace JointExpansions.AN14.Specs

def kummer_connection_right : Prop :=
  ∀ a b z : ℂ, 0 < a.re → (∀ n : ℤ, b ≠ (n : ℂ)) → 0 < z.re →
    tricomiU a b z =
      Gamma (1-b) / Gamma (1+a-b) * kummerM a b z +
      Gamma (b-1) / Gamma a * z ^ (1-b) * kummerM (1+a-b) (2-b) z

def kummer_wronskian_right : Prop :=
  ∀ a b z : ℂ, 0 < a.re → (∀ n : ℤ, b ≠ (n : ℂ)) → 0 < z.re →
    wronskian (kummerM a b) (tricomiU a b) z =
      -Gamma b * exp z * z ^ (-b) / Gamma a

end JointExpansions.AN14.Specs
