import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AuxiliaryLength

set_option autoImplicit false

namespace Specs.Geo0702.Causal.CausalLimit

open SmoothManifolds.AtlasData
open P202.MetricData P202.CompleteExponentialData
open Specs.Geo0702.Causal.Conventions
open Filter Set

universe u

/-- Uniform convergence in the auxiliary Riemannian length distance preserves
future causality when the limiting curve is Lipschitz for that distance. -/
def CausalLimitType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S) (cSeq : ℕ → ℝ → M) (c : ℝ → M),
    (∀ j, IsFutureCausalOn X.timeOrientation (cSeq j) 0 1) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, lengthDistance h (c t) (cSeq j t) < ε) →
    (∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      lengthDistance h (c s) (c t) ≤ K * |s - t|) →
    IsFutureCausalOn X.timeOrientation c 0 1

end Specs.Geo0702.Causal.CausalLimit
