import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoGauss
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AffineGeodesics

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ConeCutoff

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}

/-- Future radial cutoff with an ambient representative for use in open chart domains. -/
noncomputable def cutoff (N : ConvexNormalNeighborhood C F U) (L : Spacetime S)
    (q : U) (y : M) : ℝ := by
  classical
  exact if N.log q y ∈ L.timeOrientation.future q then
    Real.exp (1 / N.logEnergy L.metric.toPseudoMetric q y) else 0

/-- The claimed metric gradient at each point of the normal neighborhood. -/
noncomputable def gradient (N : ConvexNormalNeighborhood C F U) (L : Spacetime S)
    (q y : U) : TangentSpace S y.val := by
  classical
  exact if y ∈ N.futureTimelikeLog L.timeOrientation q then
    (-2 * Real.exp (1 / N.logEnergy L.metric.toPseudoMetric q y) /
      N.logEnergy L.metric.toPseudoMetric q y ^ 2) • N.radialVector q y else 0

abbrev CutoffType := type_of% (@cutoff)
abbrev GradientType := type_of% (@gradient)

/-- Smoothness and flatness in every chart, and the gradient formula as
the differential paired with the displayed vector by the Lorentz metric. -/
def CutoffProperties : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (L : Spacetime S),
    IsLeviCivita L.metric.toPseudoMetric C → ∀ q y : U,
    (0 < cutoff N L q y ↔ y ∈ N.futureTimelikeLog L.timeOrientation q) ∧
    (0 < cutoff N L q y →
      gradient N L q y ∈ L.timeOrientation.past y ∧
      IsTimelike L.metric.toPseudoMetric (gradient N L q y)) ∧
    ∀ (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
      (hy : y.val ∈ d.source),
      let f := fun x : Euclidean n => cutoff N L q (d.symm ⟨x, mem_univ x⟩)
      let D := (tangentStructure S).fiberCoordinates.equiv d hd y hy
      ContDiffAt ℝ (⊤ : ℕ∞) f (d y).val ∧
      (y ∉ N.futureTimelikeLog L.timeOrientation q →
        ∀ k : ℕ, iteratedFDeriv ℝ k f (d y).val = 0) ∧
      HasFDerivAt f
        (((L.metric.toPseudoMetric.form y (gradient N L q y)).comp
          D.symm.toLinearMap).toContinuousLinearMap) (d y).val

/-- At the center the cutoff and all its coordinate derivatives vanish. -/
def CenterFlatness : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (L : Spacetime S) (q : U)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (hq : q.val ∈ d.source) (k : ℕ),
    iteratedFDeriv ℝ k (fun x : Euclidean n => cutoff N L q (d.symm ⟨x, mem_univ x⟩))
      (d q).val = 0

end Specs.Geo0702.Causal.ConeCutoff
