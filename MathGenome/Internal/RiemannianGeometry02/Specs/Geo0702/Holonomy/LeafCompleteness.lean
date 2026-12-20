import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.SplittingLeaves
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.UniversalCover

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.LeafCompleteness

open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open _root_.Geo0701.Specs.UniversalDeck (Total projection)
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.LeafData
  _root_.SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData
  P202.CompletenessData P202.CoveringMetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.SplittingLeaves
open Set

universe u

/-- The ambient geodesic with initial velocity in the parallel summand
has velocity in that summand at every real time. -/
def AmbientGeodesicTangency : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k),
    IsParallelSubbundle (leviCivitaConnectionValue g) E → LengthMetricComplete g →
    ∀ w : Phase S, w.2 ∈ E.fiber w.1 →
      ∀ t : ℝ, ((riemannianGeodesicFamilyValue g).curve w t).2 ∈
        E.fiber ((riemannianGeodesicFamilyValue g).curve w t).1

/-- The equality of phases records both the leaf containing the ambient
geodesic and the equality of its affine parametrization with a leaf geodesic. -/
def GlobalLeafGeodesic : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k),
    IsParallelSubbundle (leviCivitaConnectionValue g) E → LengthMetricComplete g →
    ∀ (A : Set (ModelChart n .euclidean M)), IsCountableAdaptedAtlas (tangentDistribution E) A →
    ∀ p : M, letI := leafTopology A k p
    ∀ (T : SmoothManifold k .euclidean (leafSet A k p)) (h : RiemannianMetric T),
    HasPlaqueCharts A p T → IsIntegralLeaf (tangentDistribution E) A p T →
    ∀ (hi : IsSmoothMap T S Subtype.val),
      IsMetricPreserving h g Subtype.val (differential T S Subtype.val hi) →
    ∀ w : Phase T,
      ∃ q : ℝ → Phase T, q 0 = w ∧ IsGeodesicOn T (leviCivitaConnectionValue h) univ q ∧
        ∀ t, let L := fun z : Phase T =>
                (⟨z.1.val, differential T S Subtype.val hi z.1 z.2⟩ : Phase S)
             L (q t) = (riemannianGeodesicFamilyValue g).curve (L w) t

/-- Completeness uses the intrinsic leaf topology and the induced metric. -/
def IntrinsicLeafComplete : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k),
    IsParallelSubbundle (leviCivitaConnectionValue g) E → LengthMetricComplete g →
    ∀ (A : Set (ModelChart n .euclidean M)), IsCountableAdaptedAtlas (tangentDistribution E) A →
    ∀ p : M, letI := leafTopology A k p
    ∀ (T : SmoothManifold k .euclidean (leafSet A k p)) (h : RiemannianMetric T)
      (_ : ConnectedSpace (leafSet A k p)),
    HasPlaqueCharts A p T → IsIntegralLeaf (tangentDistribution E) A p T →
    ∀ (hi : IsSmoothMap T S Subtype.val),
      IsMetricPreserving h g Subtype.val (differential T S Subtype.val hi) →
      LengthMetricComplete h

/-- Applied to an intrinsic leaf, the pointed universal cover uses its
path-class topology and the smooth atlas lifted from that leaf. -/
def UniversalCoverComplete : Prop :=
  ∀ {k : ℕ} {N : Type u} [TopologicalSpace N] [ConnectedSpace N]
    (T : SmoothManifold k .euclidean N) (h : RiemannianMetric T) (b : N),
    LengthMetricComplete h →
    SimplyConnectedSpace (Total b) ∧
    ∃ (V : SmoothManifold k .euclidean (Total b))
      (hp : SmoothCovering V T (projection b)) (j : RiemannianMetric V),
      V.smoothStructure.val =
        maximalExtension (⊤ : ℕ∞) (SmoothManifolds.CoveringData.liftedAtlas
          T.smoothStructure.val (projection b)) ∧
      IsLocalIsometry j h (projection b) ∧
      IsMetricPreserving j h (projection b) (differential V T (projection b) hp.2.1) ∧
      LengthMetricComplete j

end Specs.Geo0702.Holonomy.LeafCompleteness
