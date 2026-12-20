import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity
import Mathlib.Topology.Semicontinuity.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Causal.UpperSeparation

open SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions (Spacetime)
open Specs.Geo0702.Causal.GlobalHyperbolicity (GloballyHyperbolic timeSeparation)
open Filter
open scoped Topology

universe u

/-- The extended limsup of the time separations along converging pairs is
bounded by the time separation at the limiting pair. -/
def TimeSeparationLimsupLe : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (p q : M) (pSeq qSeq : ℕ → M),
      Tendsto pSeq atTop (𝓝 p) → Tendsto qSeq atTop (𝓝 q) →
      limsup (fun i => timeSeparation X (pSeq i) (qSeq i)) atTop ≤ timeSeparation X p q

/-- The finite real time separation is jointly upper semicontinuous. -/
def TimeSeparationUpperSemicontinuous : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    UpperSemicontinuous (fun pq : M × M => (timeSeparation X pq.1 pq.2).toReal)

end Specs.Geo0702.Causal.UpperSeparation
