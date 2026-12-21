import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.GenomeCurves
import Mathlib.Geometry.Manifold.Diffeomorph

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
  SmoothManifolds.MaximalFlowData
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent

namespace Specs.GeoEleven.SmoothFlows

local notation "RI" => 𝓘(ℝ, ℝ)

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

/-- Maximality in the manifold differential convention. Representatives are
compared only at times where they solve the equation. -/
def MaximalThrough (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p)
    (p : M) (U : D13Unified.OpenTimeInterval) (γ : ℝ → M) : Prop :=
  0 ∈ U.carrier ∧ γ 0 = p ∧ IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ X U.carrier ∧
  ∀ (V : D13Unified.OpenTimeInterval) (η : ℝ → M),
    0 ∈ V.carrier → η 0 = p → IsMIntegralCurveOn (I := 𝓘(ℝ, E)) η X V.carrier →
    V.carrier ⊆ U.carrier ∧ EqOn γ η V.carrier

def MaximalFamily (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (F : CurveFamily M) : Prop :=
  ∀ p, MaximalThrough X p (F.interval p) (F.curve p)
end

def maximalFamily_iffType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M}
    {B : TangentBundleStructure S}
    (L : ∀ p : M, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p),
    Matches a S → (∀ p, Evaluates p (L p)) →
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (Y : SmoothField B),
    (∀ p, Y.val p = L p (X p)) →
    ∀ F : CurveFamily M, MaximalFamily X F ↔ IsMaximalFamily Y F

/-- Simultaneous existence on the maximal open time intervals through zero. -/
def maximalFamily_existsType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p), Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) X → ∃ F : CurveFamily M, MaximalFamily X F

def maximalThrough_uniqueType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M],
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (p : M) (U V : D13Unified.OpenTimeInterval)
    (γ η : ℝ → M), MaximalThrough X p U γ → MaximalThrough X p V η →
      U.carrier = V.carrier ∧ EqOn γ η U.carrier

def overlap_uniqueType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p), Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) X →
    ∀ (U V : D13Unified.OpenTimeInterval) (γ η : ℝ → M),
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ X U.carrier → IsMIntegralCurveOn (I := 𝓘(ℝ, E)) η X V.carrier →
    ∀ s ∈ U.carrier ∩ V.carrier, γ s = η s → EqOn γ η (U.carrier ∩ V.carrier)

def domain_open_smoothType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p), Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) X →
    ∀ (F : CurveFamily M), MaximalFamily X F →
      IsOpen (flowDomain F) ∧ ContMDiffOn (RI |>.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (flow F) (flowDomain F)

/-- The equality of intervals gives both directions of the domain condition. -/
def lifespan_flow_lawType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p), Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) X →
    ∀ (F : CurveFamily M), MaximalFamily X F →
    ∀ (p : M) (s : ℝ), s ∈ (F.interval p).carrier →
      (F.interval (F.curve p s)).carrier = {t | s + t ∈ (F.interval p).carrier} ∧
      ∀ t : ℝ, s + t ∈ (F.interval p).carrier →
        F.curve (F.curve p s) t = F.curve p (s + t)

def time_diffeomorphType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p), Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) X →
    ∀ (F : CurveFamily M), MaximalFamily X F →
    ∀ s : ℝ, ∃ (hs : IsOpen (timeDomain F s)) (hn : IsOpen (timeDomain F (-s))),
      let U : Opens M := ⟨timeDomain F s, hs⟩
      let V : Opens M := ⟨timeDomain F (-s), hn⟩
      ∃ h : U ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ V,
        (∀ p : U, (h p).val = F.curve p.val s) ∧
        (∀ q : V, (h.symm q).val = F.curve q.val (-s))

/-- A real frontier point of the solution interval is a finite endpoint.
A limit in the manifold allows extension to an open interval containing it. -/
def extend_at_endpointType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p), Specs.GeoEleven.Fields.SmoothFieldValue 𝓘(ℝ, E) X →
    ∀ (U : D13Unified.OpenTimeInterval) (γ : ℝ → M),
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ X U.carrier →
    ∀ (b : ℝ) (q : M), b ∈ frontier U.carrier →
    Tendsto γ (𝓝[U.carrier] b) (𝓝 q) →
    ∃ (V : D13Unified.OpenTimeInterval) (η : ℝ → M),
      U.carrier ⊆ V.carrier ∧ b ∈ V.carrier ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ, E)) η X V.carrier ∧ EqOn η γ U.carrier ∧ η b = q

end Specs.GeoEleven.SmoothFlows
