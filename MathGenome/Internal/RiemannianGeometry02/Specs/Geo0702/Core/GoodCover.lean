import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Localization.Partitions

set_option autoImplicit false

namespace Specs.Geo0702.Core.GoodCover

open SmoothManifolds.AtlasData SmoothManifolds.PartitionData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.CurveData P202.ConvexNormalData
open Set

universe u v

/-- The smooth interpolation on a finite intersection, from the chosen point
at time zero to the variable point at time one. Smoothness is joint in both
endpoints and time, by local ambient extensions even at time endpoints. -/
def IsIntersectionConnector {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (V : Set M) (σ : M → M → ℝ → M) : Prop :=
  (∀ q ∈ V, ∀ z ∈ V,
    σ q z 0 = q ∧ σ q z 1 = z ∧
    (∃ γ : PiecewiseC1Curve S 0 1,
      EqOn γ (σ q z) (Icc 0 1) ∧ IsMinimizingGeodesic S g C q z γ) ∧
    (∀ γ : PiecewiseC1Curve S 0 1, IsMinimizingGeodesic S g C q z γ →
      EqOn γ (σ q z) (Icc 0 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, σ q z t ∈ V ∧ SegmentSmoothAt S σ (t, q, z))) ∧
  ∀ q ∈ V,
    (∀ t ∈ Icc (0 : ℝ) 1, σ q q t = q) ∧
    ContinuousOn (fun w : ℝ × M => σ q w.2 w.1) (Icc 0 1 ×ˢ V)

/-- A relatively compact strongly convex good cover refining any prescribed
open cover of a smooth Riemannian manifold without boundary. -/
def ExistsGoodCover : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    {κ : Type v} (W : κ → Set M), (∀ k, IsOpen (W k)) →
    (⋃ k, W k) = univ →
    ∃ (C : Connection (tangentBundle S)) (ι : Type u)
      (p : ι → M) (U : ι → Set M) (σ : ι → M → M → ℝ → M)
      (ρ : ι → M → ℝ),
      IsLeviCivita g C ∧ Countable ι ∧
      (⋃ i, U i) = univ ∧ LocallyFinite U ∧
      (∀ i, IsConvexNormalNeighborhood S g C (p i) (U i)) ∧
      (∀ i, IsCompact (closure (U i))) ∧
      (∀ i, ∃ k, U i ⊆ W k) ∧
      (∀ i, {j | (U j ∩ closure (U i)).Nonempty}.Finite) ∧
      (∀ i j, ∀ q ∈ U i ∩ U j, ∀ z ∈ U i ∩ U j,
        EqOn (σ i q z) (σ j q z) (Icc 0 1)) ∧
      (∀ (s : Finset ι) (i : ι), i ∈ s →
        IsIntersectionConnector S g C (⋂ j ∈ s, U j) (σ i)) ∧
      IsSmoothPartition S.smoothStructure.val ρ ∧ IsSubordinate U ρ

end Specs.Geo0702.Core.GoodCover
