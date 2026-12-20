import Mathlib.Topology.Algebra.Support
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.SliceBumps

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open _root_.Geo0701.PseudoMetricData.Specs (gradient)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- A nonnegative smooth bump whose gradient at positive points of the
controlled set belongs to the specified cone. The support is closed. -/
def IsConeBump (X : Spacetime S) (O A : Set M) (cone : ∀ p, Set (TangentSpace S p))
    (H : GlobalSmooth S) : Prop :=
  tsupport H.val ⊆ O ∧ (∀ p, 0 ≤ H.val p) ∧
    ∀ p ∈ A, 0 < H.val p → gradient X.metric.toPseudoMetric H p ∈ cone p

def LocalPastBump : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ (c : ℝ) (p : M), t p = c → ∀ O : Set M, IsOpen O → p ∈ O →
    ∃ H : GlobalSmooth S, IsCompact (tsupport H.val) ∧ H.val p = 1 ∧
      IsConeBump X O {y | t y ≤ c} X.timeOrientation.past H

def LocalFutureBump : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ (c : ℝ) (p : M), t p = c → ∀ O : Set M, IsOpen O → p ∈ O →
    ∃ H : GlobalSmooth S, IsCompact (tsupport H.val) ∧ H.val p = 1 ∧
      IsConeBump X O {y | c ≤ t y} X.timeOrientation.future H

def PastSliceBump : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ (c : ℝ) (O : Set M), IsOpen O → {p | t p = c} ⊆ O →
    ∃ H : GlobalSmooth S, (∀ p, t p = c → 1 < H.val p) ∧
      IsConeBump X O {y | t y ≤ c} X.timeOrientation.past H

def FutureSliceBump : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ (c : ℝ) (O : Set M), IsOpen O → {p | t p = c} ⊆ O →
    ∃ H : GlobalSmooth S, (∀ p, t p = c → 1 < H.val p) ∧
      IsConeBump X O {y | c ≤ t y} X.timeOrientation.future H

end Specs.Geo0702.Causal.SliceBumps
