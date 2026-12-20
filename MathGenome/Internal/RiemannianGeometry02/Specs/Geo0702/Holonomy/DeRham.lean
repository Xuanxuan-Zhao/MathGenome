import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.GlobalProduct
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.InvariantSubbundles

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.DeRham

open _root_.Geo0702 (BasedLoop)
open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.LeafData
  _root_.SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.CompletenessData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open Specs.Geo0702.Holonomy.GlobalProduct (GlobalIsometry PreservesDistributions)
open Specs.Geo0702.Holonomy.LocalProduct (IsInducedPlaque IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)

universe u

attribute [local instance] leafTopology

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- Inverse local product chart with the two induced plaques as its central axes. -/
def LocalProductAt (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (p : M) : Prop :=
  ∃ (A B : Set M) (a : A) (b : B)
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

/-- The intrinsic product uses the original leaf topologies and induced pairings. -/
def IntrinsicProduct (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (A D : Set (ModelChart n .euclidean M)) (p q : M) : Prop :=
  ∃ (T : SmoothManifold k .euclidean (leafSet A k p))
    (V : SmoothManifold l .euclidean (leafSet D l q))
    (hT : IsIntegralLeaf (tangentDistribution E) A p T)
    (hV : IsIntegralLeaf (tangentDistribution F) D q V)
    (h : RiemannianMetric T) (j : RiemannianMetric V)
    (a : leafSet A k p) (b : leafSet D l q),
    ConnectedSpace (leafSet A k p) ∧ ConnectedSpace (leafSet D l q) ∧
    HasPlaqueCharts A p T ∧ HasPlaqueCharts D q V ∧
    a.val = p ∧ b.val = q ∧
    IsMetricPreserving h g Subtype.val (differential T S Subtype.val hT.1) ∧
    IsMetricPreserving j g Subtype.val (differential V S Subtype.val hV.1) ∧
    ∃ (P : SmoothManifold (k + l) .euclidean (leafSet A k p × leafSet D l q))
      (hP : IsOrdinaryProduct T V P) (G : RiemannianMetric P)
      (φ : (leafSet A k p × leafSet D l q) ≃ₜ M),
      HasProductPairing hP h j G ∧ GlobalIsometry G g φ ∧
      (∀ x, φ (x, b) = x.val) ∧ (∀ y, φ (a, y) = y.val) ∧
      PreservesDistributions E F T V φ

def GlobalProductAt (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (p : M) : Prop :=
  ∃ A D : Set (ModelChart n .euclidean M),
    IsCountableAdaptedAtlas (tangentDistribution E) A ∧
    IsCountableAdaptedAtlas (tangentDistribution F) D ∧
    IntrinsicProduct g E F A D p p

/-- Invariance under transports of all based loops, which constitute full tangent holonomy. -/
def TangentHolonomyInvariant (g : RiemannianMetric S) (p : M)
    (V : Submodule ℝ (TangentSpace S p)) : Prop :=
  ∀ (a b : ℝ) (γ : BasedLoop S a b p),
    basedTransportValue (leviCivitaConnectionValue g) γ '' (V : Set (TangentSpace S p)) =
      (V : Set (TangentSpace S p))

def LocalDeRham : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l),
    IsOrthogonalSplitting g E F →
    IsParallelSubbundle (leviCivitaConnectionValue g) E →
    IsParallelSubbundle (leviCivitaConnectionValue g) F →
    ∀ p, LocalProductAt g E F p

def GlobalDeRham : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    [SimplyConnectedSpace M] {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    LengthMetricComplete g →
    ∀ (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l),
      IsOrthogonalSplitting g E F →
      IsParallelSubbundle (leviCivitaConnectionValue g) E →
      IsParallelSubbundle (leviCivitaConnectionValue g) F →
      ∀ p, GlobalProductAt g E F p

/-- An orthogonal splitting at a base point extends to a parallel splitting inducing
both product conclusions under their respective hypotheses. -/
def HolonomyDeRham : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (p : M)
    (U V : Submodule ℝ (TangentSpace S p)),
    IsCompl U V → (∀ x ∈ U, ∀ y ∈ V, pairing g p x y = 0) →
    TangentHolonomyInvariant g p U →
    ∃ (k l : ℕ) (E : SmoothSubbundle (tangentBundle S) k)
      (F : SmoothSubbundle (tangentBundle S) l),
      E.fiber p = U ∧ F.fiber p = V ∧ IsOrthogonalSplitting g E F ∧
      IsParallelSubbundle (leviCivitaConnectionValue g) E ∧
      IsParallelSubbundle (leviCivitaConnectionValue g) F ∧
      (∀ q, LocalProductAt g E F q) ∧
      (SimplyConnectedSpace M → LengthMetricComplete g → GlobalProductAt g E F p)

end Specs.Geo0702.Holonomy.DeRham
