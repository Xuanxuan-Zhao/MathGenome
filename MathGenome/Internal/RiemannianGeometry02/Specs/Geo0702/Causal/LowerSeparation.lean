import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity
import Mathlib.Topology.Semicontinuity.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Causal.LowerSeparation

open SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions (Spacetime)
open Specs.Geo0702.Causal.GlobalHyperbolicity (GloballyHyperbolic timeSeparation)

universe u

/-- The finite time separation of a globally hyperbolic spacetime is jointly
lower semicontinuous, including at pairs where the separation is zero. -/
def LowerSemicontinuousTimeSeparation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    LowerSemicontinuous (fun pq : M × M => (timeSeparation X pq.1 pq.2).toReal)

end Specs.Geo0702.Causal.LowerSeparation
