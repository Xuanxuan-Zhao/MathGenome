import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.GenomeSections
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.MaximalFlow

open Set
open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
  SmoothManifolds.IntegralCurveData SmoothManifolds.MaximalFlowData
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open Specs.GeoEleven.GenomeSections

namespace Specs.GeoEleven.GenomeCurves

local notation "RI" => 𝓘(ℝ, ℝ)
local notation "TS" => SmoothManifolds.TangentData.TangentSpace

/-- Smoothness on an open time domain is smoothness in the actual
transported charts. The domain can itself be any open subinterval. -/
def curveSmoothOnType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches a S → ∀ (U : Set ℝ), IsOpen U → ∀ γ : ℝ → M,
    ContMDiffOn RI 𝓘(ℝ, E) ∞ γ U ↔
      ContinuousOn γ U ∧ ∀ t ∈ U, ∀ e ∈ S.smoothStructure.val, γ t ∈ e.source →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (γ s)).val) t

/-- A prescribed time velocity is transported by the tangent equivalence,
and its coordinates are the ordinary derivatives in every chart. -/
def velocityType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M}
    (B : TangentBundleStructure S)
    (L : ∀ p : M, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p),
    Matches a S → (∀ p, Evaluates p (L p)) →
    ∀ (U : Set ℝ), IsOpen U → ∀ (γ : ℝ → M) (t : ℝ), t ∈ U →
    ∀ v : TangentSpace 𝓘(ℝ, E) (γ t),
    HasMFDerivWithinAt RI 𝓘(ℝ, E) γ U t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ↔
      ContinuousAt γ t ∧
        ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
          (hp : γ t ∈ e.source),
          HasDerivAt (fun s => (e (γ s)).val)
            (B.fiberCoordinates.equiv e he (γ t) hp (L (γ t) v)) t

/-- The fields are paired pointwise by the tangent comparison. The
MathGenome predicate includes smoothness of the solution itself. -/
def integralCurveOnType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M}
    {B : TangentBundleStructure S}
    (L : ∀ p : M, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p),
    Matches a S → (∀ p, Evaluates p (L p)) →
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (Y : SmoothField B),
    (∀ p, Y.val p = L p (X p)) →
    ∀ (U : Set ℝ), IsOpen U → ∀ γ : ℝ → M,
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ X U ↔ IsIntegralCurveOn Y U γ

/-- The identity on time domains and curve values preserves the initial
condition and extensions, including the universal maximality property. -/
def maximalThroughType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M}
    {B : TangentBundleStructure S}
    (L : ∀ p : M, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p),
    Matches a S → (∀ p, Evaluates p (L p)) →
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (Y : SmoothField B),
    (∀ p, Y.val p = L p (X p)) →
    ∀ (p : M) (U : D13Unified.OpenTimeInterval) (γ : ℝ → M),
    (0 ∈ U.carrier ∧ γ 0 = p ∧ IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ X U.carrier ∧
      ∀ (V : D13Unified.OpenTimeInterval) (η : ℝ → M),
        0 ∈ V.carrier → η 0 = p → IsMIntegralCurveOn (I := 𝓘(ℝ, E)) η X V.carrier →
          V.carrier ⊆ U.carrier ∧ EqOn γ η V.carrier) ↔ IsMaximalThrough Y p U γ

/-- Joint smooth dependence uses the actual time and initial point, and
works on any open portion of the family's time-state domain. -/
def flowSmoothOnType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches a S → ∀ (F : CurveFamily M) (W : Set (ℝ × M)), IsOpen W →
    (ContMDiffOn (RI |>.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (flow F) W ↔ ∀ z ∈ W, FlowSmoothAt S F z)

end Specs.GeoEleven.GenomeCurves
