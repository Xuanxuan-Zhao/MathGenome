import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.SplittingLeaves
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductGeometry

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.LocalProduct

open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FrobeniusData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
  P202.GeodesicData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)

universe u
variable {n k l : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

def IsOrthogonalSplitting (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l) :
    Prop :=
  ∀ p, IsCompl (E.fiber p) (F.fiber p) ∧
    ∀ x ∈ E.fiber p, ∀ y ∈ F.fiber p, pairing g p x y = 0

/-- A connected embedded leaf plaque with its metric induced by inclusion. -/
def IsInducedPlaque (g : RiemannianMetric S) (E : SmoothSubbundle (tangentBundle S) k)
    {A : Set M} {T : SmoothManifold k .euclidean A} (h : RiemannianMetric T)
    (hi : IsSmoothMap T S Subtype.val) : Prop :=
  ConnectedSpace A ∧
  (∀ q : A, LinearMap.range (differential T S Subtype.val hi q) = E.fiber q.val) ∧
  ∀ (q : A) (v w : TangentSpace T q),
    pairing h q v w = pairing g q.val
      (differential T S Subtype.val hi q v) (differential T S Subtype.val hi q w)

/-- The inverse product chart maps its two central slices by the actual plaque
inclusions. Its other slices have exactly the specified tangent distributions. -/
def LocalProductNeighborhoods : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    (F : SmoothSubbundle (tangentBundle S) l),
    IsLeviCivita g C → IsOrthogonalSplitting g E F →
    IsParallelSubbundle C E → IsParallelSubbundle C F →
    ∀ p : M, ∃ (A B : Set M) (a : A) (b : B)
      (T : SmoothManifold k .euclidean A) (V : SmoothManifold l .euclidean B)
      (h : RiemannianMetric T) (j : RiemannianMetric V)
      (hi : IsSmoothMap T S Subtype.val) (hj : IsSmoothMap V S Subtype.val)
      (P : SmoothManifold (k + l) .euclidean (A × B)) (hP : IsOrdinaryProduct T V P)
      (G : RiemannianMetric P) (f : A × B → M),
      a.val = p ∧ b.val = p ∧ IsInducedPlaque g E h hi ∧ IsInducedPlaque g F j hj ∧
      HasProductPairing hP h j G ∧ Topology.IsOpenEmbedding f ∧ IsLocalIsometry G g f ∧
      (∀ x, f (x, b) = x.val) ∧ (∀ y, f (a, y) = y.val) ∧
      (∀ y : B, ∃ hs : IsSmoothMap T S (fun x => f (x, y)),
        ∀ x, LinearMap.range (differential T S _ hs x) = E.fiber (f (x, y))) ∧
      (∀ x : A, ∃ hs : IsSmoothMap V S (fun y => f (x, y)),
        ∀ y, LinearMap.range (differential V S _ hs y) = F.fiber (f (x, y)))

def TwoAdaptedCharts : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l),
    IsTorsionFree C → IsParallelSubbundle C E → IsParallelSubbundle C F →
    HasAdaptedCoordinates (tangentDistribution E) ∧
      HasAdaptedCoordinates (tangentDistribution F)

def MixedCurvature : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    (F : SmoothSubbundle (tangentBundle S) l),
    IsLeviCivita g C → IsOrthogonalSplitting g E F →
    IsParallelSubbundle C E → IsParallelSubbundle C F →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (p : M) (x y z : TangentSpace S p),
      ((x ∈ E.fiber p ∧ y ∈ F.fiber p) ∨ (x ∈ F.fiber p ∧ y ∈ E.fiber p) ∨
        (x ∈ E.fiber p ∧ y ∈ E.fiber p ∧ z ∈ F.fiber p) ∨
        (x ∈ F.fiber p ∧ y ∈ F.fiber p ∧ z ∈ E.fiber p)) →
      R.val p x y z = 0

/-- The frame is parallel in all first-distribution directions on the neighborhood.
Consequently it restricts to a parallel frame along each first plaque there. -/
def ParallelFramesAlongPlaques : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    (F : SmoothSubbundle (tangentBundle S) l),
    IsLeviCivita g C → IsOrthogonalSplitting g E F →
    IsParallelSubbundle C E → IsParallelSubbundle C F →
    ∀ p : M, ∃ (U : Set M) (hU : IsOpen U), p ∈ U ∧
      ∃ s : Fin l → LocalSection (tangentBundle S) U hU,
        (∀ q : U, LinearIndependent ℝ (fun i => (s i).val q) ∧
          Submodule.span ℝ (Set.range (fun i => (s i).val q)) = F.fiber q.val) ∧
        ∀ (X : LocalSection (tangentBundle S) U hU) (q : U) (i : Fin l),
          X.val q ∈ E.fiber q.val → covOn C U hU X (s i) q = 0

/-- Every intrinsic geodesic of an induced integral leaf maps to an ambient
geodesic with the same parameter. This applies to either parallel summand. -/
def LeavesTotallyGeodesic : Prop :=
  ∀ {n k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold k .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T))
    (E : SmoothSubbundle (tangentBundle S) k)
    (f : N → M) (hf : IsSmoothMap T S f),
    IsLeviCivita g C → IsLeviCivita h D → IsParallelSubbundle C E →
    (∀ p, LinearMap.range (differential T S f hf p) = E.fiber (f p)) →
    IsMetricPreserving h g f (differential T S f hf) →
    ∀ (I : Set ℝ), IsOpen I → ∀ (q : ℝ → Phase T), IsGeodesicOn T D I q →
      IsGeodesicOn S C I (fun t => ⟨f (q t).1, differential T S f hf (q t).1 (q t).2⟩)

end Specs.Geo0702.Holonomy.LocalProduct
