import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Set
open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MaximalFlowData (CurveFamily)
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs
open Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GeodesicBasic
open Specs.GeoEleven.GenomeMetrics
open P202.ExponentialData
open _root_.GeoEleven

namespace Specs.GeoEleven.NormalCoordinates

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle I M
local notation "Metric" => RiemannianMetricData (M := M) I
local notation "Conn" => AffineConnectionValue (M := M) I

/-- The metric ball in the tangent fiber, written in the fixed linear model
of that fiber. -/
def tangentBall (g : Metric) (p : M) (r : ℝ) : Set E :=
  {v | Real.sqrt (g.inner p ((tangentSpaceCastModel I p).symm v)
    ((tangentSpaceCastModel I p).symm v)) < r}

variable [FiniteDimensional ℝ E]

def expDomain (C : Conn) : Set TM :=
  {w | w.2 ∈ geodesicExpDomainValue C w.proj}

/-- The exponential on its natural domain, extended by the base point for
use with Mathlib's local smoothness predicates. -/
def expAt (C : Conn) (p : M) (v : TangentSpace I p) : M := by
  classical
  exact if h : v ∈ geodesicExpDomainValue C p then geodesicExpValue C p ⟨v, h⟩ else p

def movingExp (C : Conn) (w : TM) : M × M :=
  (w.proj, expAt C w.proj w.2)

/-- The actual metric ball is mapped diffeomorphically onto an open
neighborhood of its center by the time-one exponential. -/
def HasNormalBall (g : Metric) (C : Conn) (p : M) : Prop :=
  ∃ (r : ℝ) (b : PartialDiffeomorph I I E M ∞),
    0 < r ∧ b.source = tangentBall g p r ∧ 0 ∈ b.source ∧ b 0 = p ∧
    ∀ v ∈ b.source, (tangentSpaceCastModel I p).symm v ∈ geodesicExpDomainValue C p ∧
      b v = expAt C p ((tangentSpaceCastModel I p).symm v)

def normalBallType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C → ∀ p, HasNormalBall g C p

def movingInverseType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C → ∀ p : M,
    ∃ (b : PartialDiffeomorph (𝓘(ℝ, E)).tangent ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (TangentBundle 𝓘(ℝ, E) M) (M × M) ∞)
      (U : Set M) (r : ℝ),
      IsOpen U ∧ p ∈ U ∧ 0 < r ∧ (⟨p, 0⟩ : (TangentBundle 𝓘(ℝ, E) M)) ∈ b.source ∧
      b ⟨p, 0⟩ = (p, p) ∧ b.source ⊆ expDomain C ∧ EqOn b (movingExp C) b.source ∧
      ∀ (q : M), q ∈ U → ∀ v ∈ tangentBall g q r,
        (⟨q, (tangentSpaceCastModel 𝓘(ℝ, E) q).symm v⟩ : (TangentBundle 𝓘(ℝ, E) M)) ∈ b.source

/-- Comparison on each maximal time interval with the canonical family
built from the corresponding metric and its Levi-Civita connection. -/
def canonicalFamilyType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    GenomeAtlas.Matches a S →
    ∃ (L : FiberComparison E S) (e : RiemannianMetricData (M := M) 𝓘(ℝ, E) ≃ P202.MetricData.RiemannianMetric S),
      (∀ p, GenomeTangent.Evaluates p (L p)) ∧ (∀ g, PairingsAgree L g (e g)) ∧
      ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
        ∀ F : CurveFamily (TangentBundle 𝓘(ℝ, E) M), IsMaximalFamilyValue C F → ∀ w : (TangentBundle 𝓘(ℝ, E) M),
          let Q := GenomeTangent.totalEquiv (E := E) (S := S) L
          let G := Specs.Geo0702.Core.Geodesics.riemannianGeodesicFamilyValue (e g)
          (F.interval w).carrier = (G.interval (Q w)).carrier ∧
            EqOn (fun t => Q (F.curve w t)) (G.curve (Q w)) (F.interval w).carrier

end
end Specs.GeoEleven.NormalCoordinates
