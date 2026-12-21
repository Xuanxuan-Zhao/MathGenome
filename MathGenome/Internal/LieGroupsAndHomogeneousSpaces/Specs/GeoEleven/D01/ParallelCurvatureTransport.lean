import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ParallelTransport

open Set
open scoped ContDiff Manifold
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.ConnectionData P202.MetricData P202.CurvatureData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Core.TransportData
open Specs.Geo0702.Holonomy.PartnerData
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.LeviCivitaBasic
open GeoEleven.GenomeAtlas

namespace Specs.GeoEleven.ParallelCurvatureTransport

universe u v

/-- The intertwining equation for a tangent-valued trilinear tensor. -/
def Intertwines {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (B : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W)
    (P : V → W) : Prop :=
  ∀ x y z, P (A x y z) = B (P x) (P y) (P z)

section Genome

open SmoothManifolds.TangentData (TangentSpace)

local notation "LC" => leviCivitaConnectionValue
local notation "Riem" => riemannianCurvatureValue
local notation "Parallel" => Specs.Geo0702.Holonomy.Reflection.HasParallelCurvatureValue

/-- Transport between marked endpoints of every piecewise smooth path, including loops
and paths on a singleton interval. -/
def basedType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
  ∀ (g : RiemannianMetric S), Parallel (LC g) (Riem g) →
    ∀ {a b : ℝ} {p q : M} (γ : Geo0702.BasedPath S a b p q),
      let P := basedTransportValue (LC g) γ
      Intertwines ((Riem g).val p) ((Riem g).val q) P ∧
        ∀ y z : TangentSpace S p,
          P202.RicciData.ricci (Riem g) q (P y) (P z) =
            P202.RicciData.ricci (Riem g) p y z

/-- Transport on an affine geodesic segment from its left to its right endpoint. -/
def segmentType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
  ∀ (g : RiemannianMetric S), Parallel (LC g) (Riem g) →
    ∀ {a b : ℝ} (γ : Segment (LC g) a b),
      Intertwines ((Riem g).val (γ.phase γ.left).1) ((Riem g).val (γ.phase γ.right).1)
        (segmentTransportValue g γ γ.left γ.right).val

/-- Composition over any prefix of a broken geodesic, including the empty prefix. -/
def prefixType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
  ∀ (g : RiemannianMetric S), Parallel (LC g) (Riem g) →
    ∀ (γ : Broken (LC g)) (i : Fin (γ.pieces + 1)),
      Intertwines ((Riem g).val (γ.point 0)) ((Riem g).val (γ.point i))
        (prefixTransportValue g γ i).val

/-- An initial curvature identification propagates to every attainable pair
of endpoints used in the Cartan–Ambrose–Hicks comparison. -/
def attainableType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
  ∀ {m : ℕ} {N : Type v} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T} {p : M} {q : N}
    (I : TangentIsometry g h p q),
    Parallel (LC g) (Riem g) → Parallel (LC h) (Riem h) →
    Intertwines ((Riem g).val p) ((Riem h).val q) I.val →
    AttainableCurvatureAgreement I

end Genome

open Specs.GeoEleven.CurvatureDefs

/-- The same preservation laws for the intrinsic tangent bundle and its parallel
IVP along the C¹ representative of the path. -/
def intrinsicType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
    ∀ {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches e S →
    ∀ (g : GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
      (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
      (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)),
      IsLeviCivitaValue g C → RepresentsAffineCurvatureValue C R →
      HasParallelCurvatureValue C R →
      ∀ {a b : ℝ} {p q : M} (γ : Geo0702.BasedPath S a b p q),
        let c := representative γ.val
        let s : Icc a b := ⟨a, left_mem_Icc.mpr c.ordered⟩
        let t : Icc a b := ⟨b, right_mem_Icc.mpr c.ordered⟩
        let P := Specs.GeoEleven.ParallelTransport.piecewiseTransportValue C c s t
        Intertwines (R.val (c s)) (R.val (c t)) P ∧
          ∀ y z, ricciValue R (c t) (P y) (P z) = ricciValue R (c s) y z

end Specs.GeoEleven.ParallelCurvatureTransport
