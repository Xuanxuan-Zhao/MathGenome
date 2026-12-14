import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.BranchLength
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityRadius

set_option autoImplicit false

namespace Specs.Geo0701.OppositeVelocities

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.ExponentialJacobiData

universe u

/-- Two regular exponential vectors on the boundary of an injective normal
ball with a common endpoint have opposite terminal unit velocities. The
local assertion applies whenever both time-one geodesics are defined. -/
def oppositeVelocitiesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → IsMaximalFamily S C F →
    ∀ (p q : M) (r : ℝ), 0 < r →
      Geo0701Specs.InjectivityRadius.DiffeoBallValue g F p r →
      ∀ (w₁ w₂ : TangentSpace S p), w₁ ≠ w₂ →
        tangentNorm g p w₁ = r → tangentNorm g p w₂ = r →
        (⟨p, w₁⟩ : Phase S) ∈ exponentialDomain F →
        (⟨p, w₂⟩ : Phase S) ∈ exponentialDomain F →
        Function.Bijective (fiberDifferential S F p w₁) →
        Function.Bijective (fiberDifferential S F p w₂) →
        ∀ (h₁ : fiberExponential F p w₁ = q) (h₂ : fiberExponential F p w₂ = q),
          let T₁ := cast (congrArg (TangentSpace S) h₁)
            ((tangentNorm g p w₁)⁻¹ • fiberDifferential S F p w₁ w₁)
          let T₂ := cast (congrArg (TangentSpace S) h₂)
            ((tangentNorm g p w₂)⁻¹ • fiberDifferential S F p w₂ w₂)
          T₁ + T₂ = 0

end Specs.Geo0701.OppositeVelocities
