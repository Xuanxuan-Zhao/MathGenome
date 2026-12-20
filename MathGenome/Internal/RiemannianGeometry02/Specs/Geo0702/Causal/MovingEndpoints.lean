import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ArcLength
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CompactCurves

set_option autoImplicit false

namespace Specs.Geo0702.Causal.MovingEndpoints

open SmoothManifolds.AtlasData (SmoothManifold)
open P202.MetricData (RiemannianMetric)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity Specs.Geo0702.Causal.CompactCurves
open Specs.Geo0702.Causal.ArcLength (accumulatedLength)
open Set Filter
open scoped Topology

universe u

/-- One compact diamond contains every connector between sufficiently late pairs. -/
def EventuallyContainedInCompactDiamond : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (p q : M) (pSeq qSeq : ℕ → M),
      Tendsto pSeq atTop (𝓝 p) → Tendsto qSeq atTop (𝓝 q) →
      ∃ a b : M, Chronological X a p ∧ Chronological X q b ∧
        IsCompact (causalDiamond X a b) ∧
        ∀ᶠ i in atTop, ∀ (l r : ℝ) (c : ℝ → M),
          IsFutureCausalOn X.timeOrientation c l r → c l = pSeq i → c r = qSeq i →
          MapsTo c (Icc l r) (causalDiamond X a b)

/-- After discarding finitely many terms and reparametrizing by normalized auxiliary
arclength, a sequence of connectors has a uniform causal limit along a subsequence. -/
def CompactnessWithMovingEndpoints : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (h : RiemannianMetric S) (p q : M) (pSeq qSeq : ℕ → M),
      Tendsto pSeq atTop (𝓝 p) → Tendsto qSeq atTop (𝓝 q) →
      ∀ (l r : ℕ → ℝ) (cSeq : ℕ → ℝ → M),
        (∀ i, IsFutureCausalOn X.timeOrientation (cSeq i) (l i) (r i) ∧
          cSeq i (l i) = pSeq i ∧ cSeq i (r i) = qSeq i) →
        ∃ (a b : M) (N : ℕ) (dSeq : ℕ → ℝ → M) (φ : ℕ → ℕ) (d : ℝ → M),
          Chronological X a p ∧ Chronological X q b ∧ IsCompact (causalDiamond X a b) ∧
          (∀ j, let i := N + j
            IsNormalizedCausalArc X h (causalDiamond X a b) (dSeq j) ∧
            dSeq j 0 = pSeq i ∧ dSeq j 1 = qSeq i ∧
            lorentzianLength X.metric.toPseudoMetric (dSeq j) 0 1 =
              lorentzianLength X.metric.toPseudoMetric (cSeq i) (l i) (r i) ∧
            accumulatedLength h (dSeq j) 0 1 = accumulatedLength h (cSeq i) (l i) (r i) ∧
            ((∃ s : ℝ → ℝ, ContinuousOn s (Icc (l i) (r i)) ∧
              MonotoneOn s (Icc (l i) (r i)) ∧ s '' Icc (l i) (r i) = Icc 0 1 ∧
              EqOn (cSeq i) (dSeq j ∘ s) (Icc (l i) (r i))) ∨
            (EqOn (cSeq i) (fun _ => pSeq i) (Icc (l i) (r i)) ∧
              EqOn (dSeq j) (fun _ => pSeq i) (Icc 0 1)))) ∧
          IsCausalSubsequenceLimit X h (causalDiamond X a b) dSeq φ d ∧ d 0 = p ∧ d 1 = q

end Specs.Geo0702.Causal.MovingEndpoints
