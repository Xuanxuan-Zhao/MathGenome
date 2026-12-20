import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenMetric
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProductTangentSpaces

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.ProductMetric

open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open P202.MetricData (RiemannianMetric pairing)

universe u

/-- The form on the actual product tangent space is the sum of the two
pullback forms along the projections. -/
def HasProductPairing {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {P : SmoothManifold (n + m) k (M × N)}
    (hP : IsOrdinaryProduct S T P)
    (g : RiemannianMetric S) (h : RiemannianMetric T) (G : RiemannianMetric P) : Prop :=
  ∀ p v w,
    pairing G p v w =
      pairing g p.1 (differential P S Prod.fst hP.1.1 p v)
        (differential P S Prod.fst hP.1.1 p w) +
      pairing h p.2 (differential P T Prod.snd hP.1.2.1 p v)
        (differential P T Prod.snd hP.1.2.1 p w)

/-- The given boundaryless factors have an ordinary smooth Riemannian product. -/
def ProductExists : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    ∃ (P : SmoothManifold (n + m) .euclidean (M × N))
      (hP : IsOrdinaryProduct S T P), intrinsicBoundary P = ∅ ∧
      ∃ G : RiemannianMetric P, HasProductPairing hP g h G

/-- Open subsets of the factors carry the product of their induced metrics,
using the restricted smooth atlases and inclusion differentials. -/
def OpenProductExists : Prop :=
  ∀ {n m : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (U : Set M) (V : Set N) (hU : IsOpen U) (hV : IsOpen V),
    ∃ (R : Geo0701.Specs.OpenMetric.RestrictedMetric g U hU)
      (Q : Geo0701.Specs.OpenMetric.RestrictedMetric h V hV)
      (P : SmoothManifold (n + m) .euclidean (U × V))
      (hP : IsOrdinaryProduct R.manifold Q.manifold P), intrinsicBoundary P = ∅ ∧
      ∃ G : RiemannianMetric P, HasProductPairing hP R.metric Q.metric G

/-- The product metric can also be formed on any given ordinary product. -/
def MetricExists : Prop :=
  ∀ {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {P : SmoothManifold (n + m) k (M × N)}
    (hP : IsOrdinaryProduct S T P)
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    ∃ G : RiemannianMetric P, HasProductPairing hP g h G

/-- Under the tangent identification by the two projections, the derivatives
of the slices are the two canonical inclusions into the direct sum. -/
def FactorInjections : Prop :=
  ∀ {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {P : SmoothManifold (n + m) k (M × N)}
    (hP : IsOrdinaryProduct S T P) (x : M) (y : N),
    ∃ (i : IsSmoothMap S P (fun x' => (x', y)))
      (j : IsSmoothMap T P (fun y' => (x, y')))
      (E : TangentSpace P (x, y) ≃ₗ[ℝ] (TangentSpace S x × TangentSpace T y)),
      E.toLinearMap = (differential P S Prod.fst hP.1.1 (x, y)).prod
        (differential P T Prod.snd hP.1.2.1 (x, y)) ∧
      (∀ v, E (differential S P (fun x' => (x', y)) i x v) = (v, 0)) ∧
      (∀ w, E (differential T P (fun y' => (x, y')) j y w) = (0, w))

end Specs.Geo0702.Holonomy.ProductMetric
