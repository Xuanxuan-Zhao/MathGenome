import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationBlock

noncomputable section
namespace IndexGeometry.GEO12.RotationReduction
open Equivariant Equivariant.Relative Psi.Summand
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

def Spec.result : Prop :=
  ∀ (S : RotationSphere.Model) (r : Seam S.a S.b),
    (∀ x ξ, ξ ≠ 0 → r.s 1 x ξ = S.symbol x ξ) →
    ∀ (P : S.D.Op S.T) (σ : S.D.Symb S.T),
    Principal 1 P σ →
    (∀ x (ξ : Cotangent S.M x), ξ ≠ 0 → σ x ξ =
      (Real.sqrt (ξ (Geometry.sharp S.metric x ξ)) : ℂ) • S.symbol x ξ) →
    ∀ (A : Representation ℂ Circle S.D.sections) (B : Representation ℂ Circle S.T.sections),
    Translates S.a A → Translates S.b B →
    (∀ g u, P (A g u) = B g (P u)) →
    Nonempty (LinearMap.ker P ≃ₗ[ℂ] ℂ) →
    (∀ g u, P u = 0 → A g u = u) →
    Function.Surjective P →
    ClosedValue r RotationBlock.trivial

end IndexGeometry.GEO12.RotationReduction
