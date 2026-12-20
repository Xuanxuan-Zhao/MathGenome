import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.JointMap
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductComplete
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OneSheet

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.GlobalProduct

open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open _root_.Geo0701.Specs.UniversalDeck (projection)
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.LeafData _root_.SmoothManifolds.ModelData
open P202.MetricData P202.CompletenessData P202.ConnectionData
open P202.CompleteExponentialData (lengthDistance)
open P202.KillingHopfData (IsRiemannianIsometry)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.LeafContinuation (MarkedLeaf)
open Specs.Geo0702.Holonomy.JointMap (ShiftFamily IsContinuation IsJointMap)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)

universe u

attribute [local instance] leafTopology

/-- The usual Riemannian isometry predicate, allowing different dimension
indices in the two manifold records. A local diffeomorphism already forces
the indices to agree on nonempty manifolds. -/
def GlobalIsometry {n m : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold m .euclidean Y}
    (g : RiemannianMetric S) (h : RiemannianMetric T) (e : X ≃ₜ Y) : Prop :=
  IsLocalIsometry g h e ∧ IsSmoothMap T S e.symm ∧
    ∀ x y, lengthDistance h (e x) (e y) = lengthDistance g x y

/-- The axis through any point, with the other variable held fixed, has
differential image equal to the corresponding distribution. -/
def PreservesDistributions {n k l a b : ℕ} {X Y M : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M}
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (U : SmoothManifold a .euclidean X) (V : SmoothManifold b .euclidean Y)
    (f : X × Y → M) : Prop :=
  ∀ x y, ∃ (h₁ : IsSmoothMap U S (fun z => f (z, y)))
      (h₂ : IsSmoothMap V S (fun z => f (x, z))),
    LinearMap.range (differential U S _ h₁ x) = E.fiber (f (x, y)) ∧
    LinearMap.range (differential V S _ h₂ y) = F.fiber (f (x, y))

/-- The continuation map is a one-sheeted covering. Its two axes identify
the pointed covers with the entire intrinsic leaves, and it descends through
the original projections to the isometry of the product of those leaves. -/
def GlobalProductStatement : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    [SimplyConnectedSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S), LengthMetricComplete g →
    ∀ (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l),
      IsOrthogonalSplitting g E F →
      IsParallelSubbundle (leviCivitaConnectionValue g) E →
      IsParallelSubbundle (leviCivitaConnectionValue g) F →
    ∀ (A D : Set (ModelChart n .euclidean M)),
      IsCountableAdaptedAtlas (tangentDistribution E) A →
      IsCountableAdaptedAtlas (tangentDistribution F) D →
    ∀ (p : M) (R : MarkedLeaf g F D p)
      (first : (y : leafSet D l p) → MarkedLeaf g E A y.val),
    let L := first R.point
    ∃ (B : ShiftFamily first), IsContinuation R first B ∧
    ∃ (T : SmoothManifold (k + l) .euclidean (L.Space × R.Space))
      (hT : IsOrdinaryProduct L.cover R.cover T) (G : RiemannianMetric T),
      HasProductPairing hT L.coverMetric R.coverMetric G ∧
    ∃ (ψ : L.Space × R.Space ≃ₜ M), IsJointMap R first B ψ ∧
      IsCoveringMap ψ ∧ Function.Surjective ψ ∧ GlobalIsometry G g ψ ∧
      (∀ a, ψ (a, R.mark) = L.ambient a) ∧
      (∀ b, ψ (L.mark, b) = R.ambient b) ∧
    ∃ (e₁ : L.Space ≃ₜ leafSet A k R.point.val)
      (e₂ : R.Space ≃ₜ leafSet D l p),
      (∀ a, e₁ a = projection L.point a) ∧
      (∀ b, e₂ b = projection R.point b) ∧
      IsRiemannianIsometry L.coverMetric L.metric e₁ ∧
      IsRiemannianIsometry R.coverMetric R.metric e₂ ∧
    ∃ (P : SmoothManifold (k + l) .euclidean (leafSet A k R.point.val × leafSet D l p))
      (hP : IsOrdinaryProduct L.leaf R.leaf P) (H : RiemannianMetric P),
      HasProductPairing hP L.metric R.metric H ∧
    ∃ (φ : (leafSet A k R.point.val × leafSet D l p) ≃ₜ M),
      GlobalIsometry H g φ ∧
      (∀ a b, φ (projection L.point a, projection R.point b) = ψ (a, b)) ∧
      (∀ x, φ (x, R.point) = x.val) ∧
      (∀ y, φ (L.point, y) = y.val) ∧
      PreservesDistributions E F L.leaf R.leaf φ

end Specs.Geo0702.Holonomy.GlobalProduct
