import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

open MeasureTheory Set
namespace IndexGeometry.GEO12
open Geometry RicciFlow
local instance (M : Manifold) : MeasurableSpace M := borel M

def Spec.entropyReverseHeat : Prop :=
  ∀ (N : Manifold), Closed N → ∀ (g : ℝ → RiemannianMetric N) (t : ℝ), 0 < t →
    IsFlow g (Icc 0 t) → ∀ z : N → ℝ, ScalarOn N Set.univ z → (∀ x, 0 < z x) →
    ∃ u, ConjugateHeat g (Icc 0 t) u ∧ u t = z ∧ ∀ s ∈ Icc 0 t, ∀ x, 0 < u s x

end IndexGeometry.GEO12
