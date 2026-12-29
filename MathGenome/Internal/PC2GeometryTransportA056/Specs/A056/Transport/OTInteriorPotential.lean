import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential
import Mathlib.Analysis.Convex.Continuous

namespace A056.OTPotential.Spec

def volume_frontier_finiteDomain : Prop :=
  ∀ {d : ℕ} {φ : E d → EReal}, ProperConvex φ →
    euclideanVolume d (frontier (finiteDomain φ)) = 0

def locallyLipschitzOn_realPart : Prop :=
  ∀ {d : ℕ} {φ : E d → EReal}, ProperConvex φ →
    LocallyLipschitzOn (interior (finiteDomain φ)) (realPart φ)

def subdifferential_eq_singleton : Prop :=
  ∀ {d : ℕ} {φ : E d → EReal} {x : E d}, ProperConvex φ → DifferentiableAt φ x →
    subdifferential φ x = {gradient φ x}

end A056.OTPotential.Spec
