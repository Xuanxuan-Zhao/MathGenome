import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Carriers

set_option autoImplicit false

namespace Geo0702.Spin.CWEquiv.Expected

open Set P202.Cellular P202.MetricData P202.ConnectionData
  P202.LeviCivitaData P202.ConvexNormalData
open SmoothManifolds.AtlasData SmoothManifolds.PartitionData
open Nerve (OpenCover nerve vertexStar starIntersection)

universe u

/-- The locally finite nerve model of a smooth Riemannian manifold, with the
partition map, its homotopy inverse, and the open stars for bundle comparison. -/
def existsNerveModel : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    ∃ (ι : Type u) (U : OpenCover M ι) (D : Connection (tangentBundle S))
      (p : ι → M) (ρ : ι → M → ℝ),
      let K := nerve U.sets
      IsLeviCivita g D ∧
      (∀ i, IsConvexNormalNeighborhood S g D (p i) (U.sets i)) ∧
      IsSmoothPartition S.smoothStructure.val ρ ∧ IsSubordinate U.sets ρ ∧
      Countable ι ∧ (∀ i, {s ∈ K.simplices | i ∈ s}.Finite) ∧
      Nonempty (CWStructure K.Realization) ∧
      (∀ i, IsOpen (vertexStar K i)) ∧ LocallyFinite (vertexStar K) ∧
      (⋃ i, vertexStar K i) = univ ∧
      (∀ s : Finset ι, s.Nonempty →
        ((starIntersection K s).Nonempty ↔ s ∈ K.simplices) ∧
        ((starIntersection K s).Nonempty → ContractibleSpace (starIntersection K s))) ∧
      ∃ (f : C(M, K.Realization)) (h : C(K.Realization, M)),
        (∀ x i, (f x).1.weights i = ρ i x) ∧
        (h.comp f).Homotopic (ContinuousMap.id M) ∧
        (f.comp h).Homotopic (ContinuousMap.id K.Realization)

end Geo0702.Spin.CWEquiv.Expected
