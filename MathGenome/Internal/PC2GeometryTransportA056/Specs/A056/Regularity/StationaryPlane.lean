import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData
import Mathlib.Analysis.Convex.Basic

open MeasureTheory
namespace A056.StationaryPlaneSpec

def stationaryPlane : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) (P : G N m),
    (U = Set.univ ∨ ∃ b r, U = Metric.ball b r) →
    V.Stationary → V.M ⊆ {x | x.val - a ∈ planeSubspace P} →
    ∃ c : ℝ, 0 ≤ c ∧ V.val = ENNReal.ofReal c • unitPlaneVarifold U a P

end A056.StationaryPlaneSpec
