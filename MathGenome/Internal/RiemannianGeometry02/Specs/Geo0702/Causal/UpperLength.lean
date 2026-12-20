import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LocalChords

set_option autoImplicit false

namespace Specs.Geo0702.Causal.UpperLength

open SmoothManifolds.AtlasData
open P202.MetricData (RiemannianMetric)
open P202.CompleteExponentialData (lengthDistance)
open Specs.Geo0702.Causal.Conventions
open Set Filter

universe u

/-- Lorentzian length is upper semicontinuous under uniform convergence in the
auxiliary Riemannian distance to a Lipschitz future causal curve. -/
def UpperSemicontinuity : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S) (cseq : ℕ → ℝ → M) (c : ℝ → M),
    (∀ j, IsFutureCausalOn X.timeOrientation (cseq j) 0 1) →
    IsFutureCausalOn X.timeOrientation c 0 1 →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      lengthDistance h (cseq j t) (c t) < ε) →
    (∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      lengthDistance h (c s) (c t) ≤ K * |s - t|) →
    limsup (fun j => (lorentzianLength X.metric.toPseudoMetric (cseq j) 0 1 : EReal))
      atTop ≤ (lorentzianLength X.metric.toPseudoMetric c 0 1 : EReal)

end Specs.Geo0702.Causal.UpperLength
