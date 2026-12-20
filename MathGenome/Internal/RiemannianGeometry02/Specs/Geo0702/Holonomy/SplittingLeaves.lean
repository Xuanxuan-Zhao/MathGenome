import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LeviCivita
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalIntegralLeaves

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.SplittingLeaves

open _root_.Geo0702 (PiecewiseSmoothPath)
open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.DistributionData
  _root_.SmoothManifolds.FrobeniusData _root_.SmoothManifolds.LeafData
  _root_.SmoothManifolds.PathIntegrationData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData Set

universe u v

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

def canonicalCotangent (S : SmoothManifold n .euclidean M) : CotangentBundle S :=
  ⟨tangentStructure S, tangentRealization S, cotangentDual S⟩

def tangentDistribution
    (E : _root_.Geo0702.BundleData.SmoothSubbundle (tangentBundle S) k) :
    SmoothDistribution (canonicalCotangent S) k :=
  ⟨E.fiber, E.smooth⟩

/-- Either factor of a parallel splitting is involutive by itself. -/
def ParallelInvolutive : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (C : Connection (tangentBundle S))
    (E : _root_.Geo0702.BundleData.SmoothSubbundle (tangentBundle S) k),
    IsTorsionFree C → _root_.Geo0702.BundleData.IsParallelSubbundle C E →
      IsInvolutive (tangentDistribution E)

/-- The intrinsic leaves have the induced Riemannian pairing. -/
def RiemannianLeaves : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (g : RiemannianMetric S),
    IsInvolutive D → HasAdaptedCoordinates D ∧
    ∃ A : Set (ModelChart n .euclidean M), IsCountableAdaptedAtlas D A ∧
      (∀ p : M, p ∈ leafSet A k p) ∧
      (∀ p q : M, leafSet A k p = leafSet A k q ∨ Disjoint (leafSet A k p) (leafSet A k q)) ∧
      (∀ L : Set M,
        (Specs.Geo06.MaximalIntegralLeaves.IsIntegralImage.{u,max u v} D L ∧
          ∀ Q : Set M, Specs.Geo06.MaximalIntegralLeaves.IsIntegralImage.{u,max u v} D Q →
            L ⊆ Q → Q = L) ↔ ∃ p : M, L = leafSet A k p) ∧
      ∀ p : M,
        letI := leafTopology A k p
        ∃ T : SmoothManifold k .euclidean (leafSet A k p),
          ConnectedSpace (leafSet A k p) ∧
          HasPlaqueCharts A p T ∧ IsIntegralLeaf D A p T ∧
          Specs.Geo06.MaximalIntegralLeaves.HasLeafFactorization.{u,v} D A p T ∧
          ∃ (h : RiemannianMetric T) (hi : IsSmoothMap T S Subtype.val),
            ∀ (q : leafSet A k p) (x y : TangentSpace T q),
              pairing h q x y = pairing g q.val
                (differential T S Subtype.val hi q x) (differential T S Subtype.val hi q y)

/-- Tangency is tested on the open pieces of some valid subdivision. At a
break no two-sided velocity is required. -/
def IsTangentPath {C : CotangentBundle S} (D : SmoothDistribution C k)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) : Prop :=
  let f := IccExtend γ.ordered γ.toFun
  ∃ s : Subdivision a b,
    (∀ i < s.count, SmoothOnInterval S f (s.point i) (s.point (i + 1))) ∧
    ∀ i < s.count, ∀ t ∈ Ioo (s.point i) (s.point (i + 1)),
      velocity S f .twoSided t ∈ D.fiber (f t)

def TangentPathLift : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (A : Set (ModelChart n .euclidean M)),
    IsCountableAdaptedAtlas D A →
    ∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b), IsTangentPath D γ →
      let p := γ.start
      letI := leafTopology A k p
      ∀ T : SmoothManifold k .euclidean (leafSet A k p),
        HasPlaqueCharts A p T →
        ∃! η : PiecewiseSmoothPath T a b, ∀ t : Icc a b, (η t).val = γ t

end Specs.Geo0702.Holonomy.SplittingLeaves
