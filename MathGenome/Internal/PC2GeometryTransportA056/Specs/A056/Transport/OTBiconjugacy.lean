import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential

open scoped NNReal
namespace A056.OTPotential.Spec

def biconjugacy : Prop :=
  ∀ {n : ℕ} {u : E n → EReal} {K : ℝ≥0}, ProperConvex u →
    finiteDomain u = Set.univ → LipschitzWith K (realPart u) →
    conjugate (conjugate u) = u

end A056.OTPotential.Spec
