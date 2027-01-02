import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Deturck

open Set
namespace IndexGeometry.GEO12.D04_01.Spec

/-- Includes the reference metric, generating diffeomorphisms, gauge-fixed
solution and its Ricci flow pullback with the prescribed initial metric. -/
def existence : Prop := Deturck.shortTime

def principalPart : Prop := Deturck.principal

/-- The interval can be any common forward interval starting at s. -/
def uniqueness : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (I : Set ℝ) (s : ℝ), I.OrdConnected → IsLeast I s →
    ∀ g k : ℝ → RiemannianMetric M, RicciFlow.IsFlow g I → RicciFlow.IsFlow k I →
      g s = k s → EqOn g k I

end IndexGeometry.GEO12.D04_01.Spec
