import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CompactLength
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CausalLimit

set_option autoImplicit false

namespace Specs.Geo0702.Causal.CompactCurves

open SmoothManifolds.AtlasData (SmoothManifold)
open P202.MetricData (RiemannianMetric)
open P202.CurveData (speed)
open P202.CompleteExponentialData (lengthDistance)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Set Filter MeasureTheory
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- A causal arc on the unit interval, contained in (K) and of constant auxiliary
speed almost everywhere. The constant may be zero. -/
def IsNormalizedCausalArc (X : Spacetime S) (h : RiemannianMetric S)
    (K : Set M) (c : ℝ → M) : Prop :=
  IsFutureCausalOn X.timeOrientation c 0 1 ∧ MapsTo c (Icc 0 1) K ∧
    ∃ v : ℝ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), speed h c t = v

/-- A Lipschitz future causal limit in (K), with uniform convergence along the
specified subsequence in the auxiliary Riemannian distance. -/
def IsCausalSubsequenceLimit (X : Spacetime S) (h : RiemannianMetric S)
    (K : Set M) (cSeq : ℕ → ℝ → M) (φ : ℕ → ℕ) (c : ℝ → M) : Prop :=
  StrictMono φ ∧ IsFutureCausalOn X.timeOrientation c 0 1 ∧ MapsTo c (Icc 0 1) K ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      lengthDistance h (c s) (c t) ≤ L * |s - t|) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      lengthDistance h (c t) (cSeq (φ j) t) < ε)

abbrev CompactLengthBound : Prop := Specs.Geo0702.Causal.CompactLength.CompactLengthBound.{u}

def CompactCausalArcs : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), StronglyCausal X →
    ∀ (h : RiemannianMetric S) (K : Set M), IsCompact K →
    ∀ (cSeq : ℕ → ℝ → M), (∀ j, IsNormalizedCausalArc X h K (cSeq j)) →
      ∃ (φ : ℕ → ℕ) (c : ℝ → M), IsCausalSubsequenceLimit X h K cSeq φ c

def CompactCausalArcsWithConvergingEndpoints : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), StronglyCausal X →
    ∀ (h : RiemannianMetric S) (K : Set M), IsCompact K →
    ∀ (cSeq : ℕ → ℝ → M), (∀ j, IsNormalizedCausalArc X h K (cSeq j)) →
    ∀ p q : M, Tendsto (fun j => cSeq j 0) atTop (𝓝 p) →
      Tendsto (fun j => cSeq j 1) atTop (𝓝 q) →
      ∃ (φ : ℕ → ℕ) (c : ℝ → M),
        IsCausalSubsequenceLimit X h K cSeq φ c ∧ c 0 = p ∧ c 1 = q

def CompactCausalArcsWithFixedEndpoints : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), StronglyCausal X →
    ∀ (h : RiemannianMetric S) (K : Set M), IsCompact K →
    ∀ (cSeq : ℕ → ℝ → M), (∀ j, IsNormalizedCausalArc X h K (cSeq j)) →
    ∀ p q : M, (∀ j, cSeq j 0 = p) → (∀ j, cSeq j 1 = q) →
      ∃ (φ : ℕ → ℕ) (c : ℝ → M),
        IsCausalSubsequenceLimit X h K cSeq φ c ∧ c 0 = p ∧ c 1 = q

end Specs.Geo0702.Causal.CompactCurves
