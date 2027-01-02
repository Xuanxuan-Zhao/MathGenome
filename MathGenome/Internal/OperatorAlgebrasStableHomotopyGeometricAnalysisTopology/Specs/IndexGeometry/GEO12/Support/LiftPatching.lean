import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftLocalization

namespace IndexGeometry.GEO12.LiftPatching
open Psi LiftBundleGeometry LiftLocalization
def Spec.patchExpansion : Prop :=
  LiftApproximation.Spec.partialActions → LiftApproximation.Spec.partialCompact →
  LiftApproximation.Spec.liftOrder → LiftApproximation.Spec.principalLimit →
  LiftApproximation.Spec.frameLimit →
  ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {P : Action D T} {σ : Symbol D T} {rapid : Prop},
    LocalExpansion P σ rapid →
    (∃ Q a, Approximation P σ Q a) ∧ (rapid → CompactLoss P)
end IndexGeometry.GEO12.LiftPatching
