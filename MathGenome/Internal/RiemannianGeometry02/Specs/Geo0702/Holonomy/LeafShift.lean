import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafCompleteness
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.MixedRectangle
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.TransverseTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.LeafShift

open Set
open _root_.Geo0702 (BasedPath PiecewiseSmoothPath)
open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open _root_.Geo0701.Specs.UniversalDeck (Total projection distinguished)
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.LeafData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.MaximalFlowData
  _root_.SmoothManifolds.CoveringData
open P202.MetricData P202.CompletenessData
open P202.ExponentialJacobiData (castTangent)
open P202Specs.Topology (SubgroupCover)
open P202.KillingHopfData (IsRiemannianIsometry)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue riemannianGeodesicFamilyValue)
open Specs.Geo0702.Core.TransportData (transportAtValue)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.MixedRectangle (firstTime lastTime UnitTime rectanglePhase)
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)
open Specs.Geo0702.Holonomy.TransverseTransport (IsImagePath)

universe u
variable {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The endpoint of the actual affine geodesic with the indicated initial data. -/
def geodesicEnd (g : RiemannianMetric S) (x : M) (v : TangentSpace S x) : M :=
  ((riemannianGeodesicFamilyValue g).curve ⟨x, v⟩ 1).1

/-- The path class is represented by a leaf path, and the rectangle uses its
actual ambient image with the same parameter. -/
def HasRectangleEndpoints {N N' : Type u} [TopologicalSpace N] [TopologicalSpace N']
    {T : SmoothManifold k .euclidean N}
    (g : RiemannianMetric S) (i : N → M) (j : N' → M) (b : N)
    (v : TangentSpace S (i b)) (f : Total b → N') : Prop :=
  ∀ (q : N) (α : BasedPath T 0 1 b q) (γ : BasedPath S 0 1 (i b) (i q)),
    IsImagePath i α γ →
    j (f (SubgroupCover.mk ⊥ α.toPath)) =
      (rectanglePhase g γ.val (castTangent S γ.property.1.symm v) (1, 1)).1

/-- The unique continuous based lift between the two universal covers is a
Riemannian isometry for the given covering metrics. -/
def BasedIsometricLift : Prop :=
  ∀ {k : ℕ} {X Y N : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    {V : SmoothManifold k .euclidean X} {W : SmoothManifold k .euclidean Y}
    {U : SmoothManifold k .euclidean N}
    (gV : RiemannianMetric V) (gW : RiemannianMetric W) (j : RiemannianMetric U)
    (f : X → N) (p : Y → N) (b : X) (c : Y),
    IsLocalIsometry gV j f → IsLocalIsometry gW j p →
    P202Specs.Topology.Covering f → P202Specs.Topology.Covering p → f b = p c →
    ∃ B : X ≃ₜ Y,
      IsRiemannianIsometry gV gW B ∧ B b = c ∧ (∀ z, p (B z) = f z) ∧
      ∀ L : C(X, Y), L b = c → (∀ z, p (L z) = f z) → ∀ z, L z = B z

/-- The connected source and target are the intrinsic leaves of the same
adapted atlas. Their metrics and the two covering metrics are the induced
ones. The differential is compared in the ambient tangent spaces, via the
two leaf inclusions. -/
def LeafShiftStatement : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), LengthMetricComplete g →
    ∀ (E : SmoothSubbundle (P202.ConnectionData.tangentBundle S) k)
      (F : SmoothSubbundle (P202.ConnectionData.tangentBundle S) l),
      IsOrthogonalSplitting g E F →
      IsParallelSubbundle (leviCivitaConnectionValue g) E →
      IsParallelSubbundle (leviCivitaConnectionValue g) F →
    ∀ (A : Set (ModelChart n .euclidean M)),
      IsCountableAdaptedAtlas (tangentDistribution E) A →
    ∀ (x : M) (v : TangentSpace S x), v ∈ F.fiber x →
    let y := geodesicEnd g x v
    letI := leafTopology A k x
    letI := leafTopology A k y
    ∀ (T : SmoothManifold k .euclidean (leafSet A k x))
      (U : SmoothManifold k .euclidean (leafSet A k y))
      (h : RiemannianMetric T) (j : RiemannianMetric U)
      (_ : ConnectedSpace (leafSet A k x)) (_ : ConnectedSpace (leafSet A k y)),
      HasPlaqueCharts A x T → HasPlaqueCharts A y U →
    ∀ (hT : IsIntegralLeaf (tangentDistribution E) A x T)
      (hU : IsIntegralLeaf (tangentDistribution E) A y U),
      IsMetricPreserving h g Subtype.val (differential T S Subtype.val hT.1) →
      IsMetricPreserving j g Subtype.val (differential U S Subtype.val hU.1) →
    ∀ (b : leafSet A k x) (c : leafSet A k y) (hb : b.val = x) (hc : c.val = y),
    ∀ (V : SmoothManifold k .euclidean (Total b))
      (W : SmoothManifold k .euclidean (Total c))
      (gV : RiemannianMetric V) (gW : RiemannianMetric W),
      IsSmoothCovering V T (projection b) → IsSmoothCovering W U (projection c) →
    ∀ (hproj : IsLocalIsometry gV h (projection b)), IsLocalIsometry gW j (projection c) →
    ∃ (f : Total b → leafSet A k y) (hf : IsLocalIsometry gV j f),
      f (distinguished b).val = c ∧
      HasRectangleEndpoints (T := T) g Subtype.val Subtype.val b
        (castTangent S hb.symm v) f ∧
      (∀ z : Total b,
        ∃ β : BasedPath S 0 1 (projection b z).val (f z).val,
          (∀ (q : leafSet A k x) (α : BasedPath T 0 1 b q)
              (γ : BasedPath S 0 1 b.val q.val),
            IsImagePath Subtype.val α γ → SubgroupCover.mk ⊥ α.toPath = z →
            ∀ s : UnitTime, β.val s =
              (rectanglePhase g γ.val
                (castTangent S (hb.symm.trans γ.property.1.symm) v) (1, s)).1) ∧
          ∀ w : TangentSpace V z,
            differential U S Subtype.val hU.1 (f z)
              (differential V U f hf.1.1 z w) =
            Specs.Geo0702.Core.TransportData.basedTransportValue
              (leviCivitaConnectionValue g) β
              (differential T S Subtype.val hT.1 (projection b z)
                (differential V T (projection b) hproj.1.1 z w))) ∧
      IsCoveringMap f ∧ Function.Surjective f ∧
      ∃ B : Total b ≃ₜ Total c,
        IsRiemannianIsometry gV gW B ∧
        B (distinguished b).val = (distinguished c).val ∧
        (∀ z, projection c (B z) = f z) ∧
        ∀ L : C(Total b, Total c),
          L (distinguished b).val = (distinguished c).val →
          (∀ z, projection c (L z) = f z) →
          ∀ z, L z = B z

end Specs.Geo0702.Holonomy.LeafShift
