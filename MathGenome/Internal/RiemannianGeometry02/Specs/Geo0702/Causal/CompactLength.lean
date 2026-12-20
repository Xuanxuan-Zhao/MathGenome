import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.CompactLength

open SmoothManifolds.AtlasData (SmoothManifold)
open P202.CurveData (speed)
open P202.MetricData (RiemannianMetric)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Set

universe u

/-- The auxiliary Riemannian lengths of future causal arcs in a fixed compact set
of a strongly causal spacetime admit a common finite bound. -/
def CompactLengthBound : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), StronglyCausal X →
      ∀ (h : RiemannianMetric S) (K : Set M), IsCompact K →
        ∃ B : ℝ, 0 ≤ B ∧
          ∀ (c : ℝ → M) (a b : ℝ),
            IsFutureCausalOn X.timeOrientation c a b → MapsTo c (Icc a b) K →
              (∫ t in a..b, speed h c t) ≤ B

end Specs.Geo0702.Causal.CompactLength
