import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0107
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FreeLoops
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicSegments

set_option autoImplicit false

namespace Specs.Geo0701.ShortLoopHomotopy

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurveData
  P202.GeodesicData P202.CompleteExponentialData P202.ConvexNormalData
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic nontrivial)
open _root_.D13Unified (OpenTimeInterval)
open unitInterval Set
open scoped ENNReal

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- Endpoint pairs whose length distance is at most twice the chosen radius. -/
abbrev ClosePairs (g : RiemannianMetric S) (δ : ℝ) :=
  {z : M × M // lengthDistance g z.1 z.2 ≤ 2 * δ}

/-- The diameter bound includes empty and singleton subsets. -/
def SmallNeighborhoods (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (δ : ℝ) : Prop :=
  ∀ A : Set M, (∀ x ∈ A, ∀ y ∈ A, lengthDistance g x y ≤ 2 * δ) →
    ∃ (p : M) (U : Set M), A ⊆ U ∧ IsConvexNormalNeighborhood S g C p U

/-- Position on the closed parameter interval, with an open affine extension
and speed equal to the global distance. -/
structure IsShortConnector (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (δ : ℝ)
    (connector : C(ClosePairs g δ × I, M)) : Prop where
  source (z : ClosePairs g δ) : connector (z, 0) = z.val.1
  target (z : ClosePairs g δ) : connector (z, 1) = z.val.2
  diagonal (z : ClosePairs g δ) (h : z.val.1 = z.val.2) (t : I) :
    connector (z, t) = z.val.1
  realizes (z : ClosePairs g δ) :
    ∃ (γ : PiecewiseC1Curve S 0 1) (J : OpenTimeInterval) (q : ℝ → Phase S),
      IsMinimizingGeodesic S g C z.val.1 z.val.2 γ ∧
      Icc 0 1 ⊆ J.carrier ∧ IsGeodesicOn S C J.carrier q ∧
      (∀ t : I, connector (z, t) = γ t ∧ γ t = (q t).1 ∧
        tangentNorm g (q t).1 (q t).2 = lengthDistance g z.val.1 z.val.2)
  stays (z : ClosePairs g δ) {p : M} {U : Set M}
    (hU : IsConvexNormalNeighborhood S g C p U)
    (hx : z.val.1 ∈ U) (hy : z.val.2 ∈ U) (t : I) : connector (z, t) ∈ U

def connector_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    ∃ (C : Connection (tangentBundle S)) (δ : ℝ) (connector : C(ClosePairs g δ × I, M)),
      IsLeviCivita g C ∧ 0 < δ ∧ SmallNeighborhoods g C δ ∧ IsShortConnector g C δ connector

def close_loopsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) {δ : ℝ}
    (connector : C(ClosePairs g δ × I, M)), 0 < δ → IsShortConnector g C δ connector →
    ∀ α β : Loop M, (∀ t : I, lengthDistance g (α.2 t) (β.2 t) ≤ δ) →
      freelyHomotopic α β

/-- Replacement holds inside every convex normal neighborhood containing
the arc. A neighborhood exists by SmallNeighborhoods for arcs of this size. -/
def arc_replacementType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) {δ : ℝ}
    (connector : C(ClosePairs g δ × I, M)) (hδ : 0 < δ), IsShortConnector g C δ connector →
    ∀ (a : C(I, M)) (hd : ∀ s t : I, lengthDistance g (a s) (a t) ≤ δ)
      {p : M} {U : Set M}, IsConvexNormalNeighborhood S g C p U →
      (∀ t : I, a t ∈ U) →
      let z : ClosePairs g δ := ⟨(a 0, a 1), (hd 0 1).trans (by linarith [hδ])⟩
      ∃ H : C(I × I, M), (∀ s t : I, H (s, t) ∈ U) ∧
        (∀ t : I, H (0, t) = a t) ∧ (∀ t : I, H (1, t) = connector (z, t)) ∧
        (∀ s : I, H (s, 0) = a 0 ∧ H (s, 1) = a 1)

def short_loops_trivialType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) {δ : ℝ} (connector : C(ClosePairs g δ × I, M)),
    0 < δ → IsShortConnector g C δ connector →
    ∀ α : Loop M, Geo0701.FreeLoops.Specs.length g α ≤ ENNReal.ofReal δ →
      ¬ nontrivial α

end Specs.Geo0701.ShortLoopHomotopy
