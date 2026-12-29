import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS

open Complex
namespace JointExpansions.AN14.Specs

/-- Corollary 2.5, on the exterior of the unit circle about 1 in the principal slit. -/
def gaussConnectAtInfinity : Prop :=
  ∀ a b c : ℂ, (∀ n : ℤ, a-b ≠ n) → allowed c →
    ∀ z : ℂ, 1 < ‖1-z‖ → z ∈ gaussDomain →
      let v := 1 / (1-z)
      gaussF a b c z =
        Gamma c * Gamma (b-a) / (Gamma (c-a) * Gamma b) *
          (1-z) ^ (-a) * gaussF a (c-b) (1+a-b) v +
        Gamma c * Gamma (a-b) / (Gamma a * Gamma (c-b)) *
          (1-z) ^ (-b) * gaussF (c-a) b (1+b-a) v

end JointExpansions.AN14.Specs
