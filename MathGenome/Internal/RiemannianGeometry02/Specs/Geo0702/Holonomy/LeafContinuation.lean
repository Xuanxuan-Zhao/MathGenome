import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafShift
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PathReplacements

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.LeafContinuation

open Set
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.LeafData
  _root_.SmoothManifolds.CoveringData
open _root_.Geo0701.Specs.UniversalDeck (Total projection distinguished)
open _root_.Geo0702 (BasedPath)
open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open P202.MetricData P202.ConnectionData P202.CompletenessData P202.KillingHopfData
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.TransverseTransport (IsImagePath)

universe u

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

attribute [local instance] leafTopology

/-- A marked intrinsic leaf, with its induced metric and the pullback
metric on its pointed universal cover. -/
structure MarkedLeaf (g : RiemannianMetric S) (E : SmoothSubbundle (tangentBundle S) k)
    (A : Set (ModelChart n .euclidean M)) (x : M) where
  leaf : SmoothManifold k .euclidean (leafSet A k x)
  metric : RiemannianMetric leaf
  connected : ConnectedSpace (leafSet A k x)
  plaques : HasPlaqueCharts A x leaf
  integral : IsIntegralLeaf (tangentDistribution E) A x leaf
  induced : IsMetricPreserving metric g Subtype.val (differential leaf S Subtype.val integral.1)
  point : leafSet A k x
  point_val : point.val = x
  cover : SmoothManifold k .euclidean (Total point)
  coverMetric : RiemannianMetric cover
  covering : IsSmoothCovering cover leaf (projection point)
  coverIsometry : IsLocalIsometry coverMetric metric (projection point)

namespace MarkedLeaf

variable {g : RiemannianMetric S} {E : SmoothSubbundle (tangentBundle S) k}
  {A : Set (ModelChart n .euclidean M)} {x : M}

abbrev Space (L : MarkedLeaf g E A x) := Total L.point

abbrev mark (L : MarkedLeaf g E A x) : L.Space := (distinguished L.point).val

def ambient (L : MarkedLeaf g E A x) : L.Space → M :=
  Subtype.val ∘ projection L.point

theorem ambient_smooth (L : MarkedLeaf g E A x) : IsSmoothMap L.cover S L.ambient :=
  fun z => _root_.SmoothManifolds.manifoldContDiffAt_comp
    L.leaf.smoothStructure.property.1.1 (L.covering.2.1 z) (L.integral.1 (projection L.point z))

def tangentAtMark (L : MarkedLeaf g E A x) :
    TangentSpace L.cover L.mark →ₗ[ℝ] TangentSpace S x :=
  (P202.ExponentialJacobiData.castTangent S
    (show L.ambient L.mark = x from L.point_val)).toLinearMap.comp
      (differential L.cover S L.ambient L.ambient_smooth L.mark)

end MarkedLeaf

/-- Transport on the marked covers of the first leaves, indexed by classes
of paths in the intrinsic second leaf. Its marked differential is the
actual ambient parallel transport, which specifies each geodesic shift
and hence its finite compositions by rigidity. -/
def ContinuationStatement : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), LengthMetricComplete g →
    ∀ (E : SmoothSubbundle (tangentBundle S) k)
      (F : SmoothSubbundle (tangentBundle S) l),
      IsOrthogonalSplitting g E F →
      IsParallelSubbundle (leviCivitaConnectionValue g) E →
      IsParallelSubbundle (leviCivitaConnectionValue g) F →
    ∀ (A D : Set (ModelChart n .euclidean M)),
      IsCountableAdaptedAtlas (tangentDistribution E) A →
      IsCountableAdaptedAtlas (tangentDistribution F) D →
    ∀ (p : M) (L : MarkedLeaf g F D p)
      (first : (b : leafSet D l p) → MarkedLeaf g E A b.val),
    ∃ (B : ∀ {x y : leafSet D l p}, Path.Homotopic.Quotient x y →
          (first x).Space ≃ₜ (first y).Space)
      (hmark : ∀ {x y} (c : Path.Homotopic.Quotient x y), B c (first x).mark = (first y).mark),
      (∀ {x y} (c : Path.Homotopic.Quotient x y),
        IsRiemannianIsometry (first x).coverMetric (first y).coverMetric (B c)) ∧
      (∀ x, B (.refl x) = Homeomorph.refl _) ∧
      (∀ {x y z : leafSet D l p} (c : Path.Homotopic.Quotient x y)
        (d : Path.Homotopic.Quotient y z), B (c.trans d) = (B c).trans (B d)) ∧
      (∀ {x y : leafSet D l p} (c : Path.Homotopic.Quotient x y), B c.symm = (B c).symm) ∧
      ∀ {x y : leafSet D l p} {a b : ℝ} (β : BasedPath L.leaf a b x y)
        (γ : BasedPath S a b x.val y.val), IsImagePath Subtype.val β γ →
        ∀ (hs : IsSmoothMap (first x).cover (first y).cover (B (.mk β.toPath)))
          (w : TangentSpace (first x).cover (first x).mark),
          (first y).tangentAtMark
              (P202.ExponentialJacobiData.castTangent (first y).cover
                (hmark (.mk β.toPath))
                (differential (first x).cover (first y).cover (B (.mk β.toPath)) hs
                  (first x).mark w)) =
            basedTransportValue (leviCivitaConnectionValue g) γ ((first x).tangentAtMark w)

end Specs.Geo0702.Holonomy.LeafContinuation
