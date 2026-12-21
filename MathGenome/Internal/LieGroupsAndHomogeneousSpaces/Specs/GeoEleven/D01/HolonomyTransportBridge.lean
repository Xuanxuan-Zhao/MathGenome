import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HolonomyDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ParallelTransport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.DeRham
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set
open scoped ContDiff Manifold
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open _root_.GeoEleven (RiemannianMetricData)
open _root_.GeoEleven.GenomeAtlas _root_.GeoEleven.GenomeTangent
open Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.GenomeMetrics
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.RiemannianDefs
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Core.TransportData (basedTransportValue)

namespace Specs.GeoEleven.HolonomyTransportBridge

def full_eq_restrictedType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) I) (C : AffineConnectionValue (M := M) I)
    (hC : IsLeviCivitaConnectionValue g C) (p : M),
    fullHolonomyValue g C hC p = restrictedHolonomyValue g C hC p

/-- Matching traces up to a smooth, nondecreasing endpoint-preserving
change of parameter. Constant intervals in the parameter are allowed. -/
def Reparametrizes {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {n : ℕ} {S : SmoothManifold n .euclidean M} {a b : ℝ} {p q : M}
    (γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q) (η : _root_.Geo0702.BasedPath S a b p q) : Prop :=
  ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Monotone φ ∧ φ a = a ∧ φ b = b ∧
    ∀ t : Icc a b, γ.val.curve (φ t) = η.val t

/-- The transport comparison uses the canonical differentiation-based
identification of tangent vectors and permits a smooth change of parameter. -/
def comparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches e S →
    ∃ (L : FiberComparison E S)
      (m : RiemannianMetricData (M := M) 𝓘(ℝ, E) ≃ P202.MetricData.RiemannianMetric S),
      (∀ p, Evaluates p (L p)) ∧ (∀ g, PairingsAgree L g (m g)) ∧
      (∀ {a b : ℝ} {p q : M} (γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q),
        ∃ η : _root_.Geo0702.BasedPath S a b p q, Reparametrizes γ η) ∧
      (∀ {a b : ℝ} {p q : M} (η : _root_.Geo0702.BasedPath S a b p q),
        ∃ γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q, ∀ t : Icc a b, γ.val.curve t = η.val t) ∧
      (∀ g C, IsLeviCivitaConnectionValue g C →
        ∀ {a b : ℝ} {p q : M} (γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q)
          (η : _root_.Geo0702.BasedPath S a b p q),
          Reparametrizes γ η →
          ∀ v w, IsParallelTransportValue C γ v w ↔
            basedTransportValue (leviCivitaConnectionValue (m g)) η (L p v) = L q w) ∧
      ∀ g C (hC : IsLeviCivitaConnectionValue g C) (p : M),
        (∀ A : TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p,
          A ∈ fullHolonomyValue g C hC p ↔
            ∃ (a b : ℝ) (η : _root_.Geo0702.BasedLoop S a b p), ∀ v,
              basedTransportValue (leviCivitaConnectionValue (m g)) η (L p v) = L p (A v)) ∧
        ∀ W : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p),
          HolonomyInvariantValue g C hC p W ↔
          Specs.Geo0702.Holonomy.DeRham.TangentHolonomyInvariant (m g) p
            (W.map (L p).toLinearMap)

end Specs.GeoEleven.HolonomyTransportBridge
