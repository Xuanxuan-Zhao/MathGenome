import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.NormalData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.CausalCap

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open P202.ConnectionData P202.GeodesicData
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity Specs.Geo0702.Causal.NormalData
open Specs.Geo0702.Causal.TimeFunctions
open Set Filter
open scoped Topology

universe u

/-- Both caps are confined and compact for all apexes sufficiently close to the
slice point. Under time reversal the future cap becomes the displayed past cap
because `-t y ≤ -t p` is equivalent to `t p ≤ t y`. -/
def EventuallyCompactCaps : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsTimeFunction X t →
    ∀ (p : M) (V : Set M), IsOpen V → p ∈ V → IsCompact (closure V) →
    ∀ᶠ q in 𝓝 p,
      q ∈ V ∧
      (let A := causalFuture X q ∩ {y | t y ≤ t p}; A ⊆ V ∧ IsCompact A) ∧
      (let A := causalPast X q ∩ {y | t p ≤ t y}; A ⊆ V ∧ IsCompact A)

/-- A single short future timelike affine geodesic through the slice point
supplies arbitrarily close apexes for the future and time-reversed caps. -/
def CompactCapsAlongGeodesic : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {V : Set M},
      IsLeviCivita X.metric.toPseudoMetric C →
      ConvexNormalNeighborhood C F V →
      ∀ p ∈ V, IsCompact (closure V) →
      ∃ (v : TangentSpace S p) (ε : ℝ), 0 < ε ∧ v ∈ X.timeOrientation.future p ∧
        let w : Phase S := ⟨p, v⟩
        let γ : ℝ → M := fun s => (F.curve w s).1
        γ 0 = p ∧ ContinuousAt γ 0 ∧ Icc (-ε) ε ⊆ (F.interval w).carrier ∧
        IsGeodesicOn S C (Icc (-ε) ε) (F.curve w) ∧
        IsFutureTimelikeOn X.timeOrientation γ (-ε) ε ∧ MapsTo γ (Icc (-ε) ε) V ∧
        (∀ s ∈ Ico (-ε) 0, Chronological X (γ s) p ∧
          (let A := causalFuture X (γ s) ∩ {y | t y ≤ t p}; A ⊆ V ∧ IsCompact A)) ∧
        (∀ s ∈ Ioc 0 ε, Chronological X p (γ s) ∧
          (let A := causalPast X (γ s) ∩ {y | t p ≤ t y}; A ⊆ V ∧ IsCompact A))

end Specs.Geo0702.Causal.CausalCap
