import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CWEquiv

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.PartitionData
open P202.ConnectionData P202.ConvexNormalData P202.Cellular
open Geo0702.Spin.Nerve
open Specs.Geo0702.Core.GoodCover
open Set
namespace Specs.IndexGeometry.GEO12.GoodCover
open _root_.IndexGeometry.GEO12

/-- A finite good cover with smooth geodesic contractions in a compatible
boundaryless atlas and the associated partition equivalence. -/
def Model (M : Manifold) {ι : Type} (U : OpenCover M ι) : Prop :=
  Finite ι ∧
  ∃ (S : SmoothManifold M.dim .euclidean M) (g : P202.MetricData.RiemannianMetric S)
    (D : Connection (tangentBundle S)) (p : ι → M)
    (σ : ι → M → M → ℝ → M) (ρ : ι → M → ℝ),
    IsSmoothMap M.presentation S id ∧ IsSmoothMap S M.presentation id ∧
    P202.LeviCivitaData.IsLeviCivita g D ∧
    (∀ i, IsConvexNormalNeighborhood S g D (p i) (U.sets i)) ∧
    (∀ i j, ∀ q ∈ U.sets i ∩ U.sets j, ∀ z ∈ U.sets i ∩ U.sets j,
      EqOn (σ i q z) (σ j q z) (Icc 0 1)) ∧
    (∀ (s : Finset ι) (i : ι), i ∈ s →
      IsIntersectionConnector S g D (⋂ j ∈ s, U.sets j) (σ i) ∧
      ((⋂ j ∈ s, U.sets j).Nonempty → ContractibleSpace (⋂ j ∈ s, U.sets j))) ∧
    IsSmoothPartition S.smoothStructure.val ρ ∧ IsSubordinate U.sets ρ ∧
    (nerve U.sets).simplices.Finite ∧
    (∃ C : CWStructure (nerve U.sets).Realization, Finite (Σ n, C.toCellStructure.Cell n)) ∧
    ∃ e : ContinuousMap.HomotopyEquiv M (nerve U.sets).Realization,
      ∀ x i, (e x).1.weights i = ρ i x

def finiteGoodCover : Prop :=
  ∀ (M : Manifold), Closed M → ∀ {κ : Type} (W : κ → Set M),
    (∀ k, IsOpen (W k)) → (⋃ k, W k) = univ →
    ∃ (ι : Type) (U : OpenCover M ι) (r : ι → κ),
      Model M U ∧ ∀ i, U.sets i ⊆ W (r i)

/-- Simultaneous refinement on the domain of a comparison map.
Taking the identity gives common refinements on one base. -/
def compatible : Prop :=
  ∀ (M N : Manifold), Closed M → ∀ (f : C(M,N)) {κ τ : Type}
    (W : κ → Set M) (V : τ → Set N),
    (∀ k, IsOpen (W k)) → (⋃ k, W k) = univ →
    (∀ j, IsOpen (V j)) → (⋃ j, V j) = univ →
    ∃ (ι : Type) (U : OpenCover M ι) (r : ι → κ) (a : ι → τ),
      Model M U ∧ ∀ i, U.sets i ⊆ W (r i) ∧ MapsTo f (U.sets i) (V (a i))

end Specs.IndexGeometry.GEO12.GoodCover
