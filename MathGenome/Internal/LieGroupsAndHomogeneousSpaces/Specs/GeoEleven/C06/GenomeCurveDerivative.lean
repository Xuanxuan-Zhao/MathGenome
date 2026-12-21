import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AffineFrames
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0105

open Set Filter
open scoped ContDiff Manifold Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData

namespace Specs.GeoEleven.GenomeCurveDerivative

open AffineDefs GeodesicDefs

def restrictType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (C : AffineConnectionValue (M := M) I)
    {γ : ℝ → M} {V : (t : ℝ) → TangentSpace I (γ t)} {s r : Set ℝ}
    {t : ℝ} {D : TangentSpace I (γ t)},
  r ⊆ s → HasCovariantDerivativeWithinAtValue C γ V s t D →
    HasCovariantDerivativeWithinAtValue C γ V r t D

def openDomainType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (C : AffineConnectionValue (M := M) I)
    {γ : ℝ → M} {V : (t : ℝ) → TangentSpace I (γ t)} {s : Set ℝ}
    {t : ℝ} {D : TangentSpace I (γ t)},
  s ∈ 𝓝 t → (HasCovariantDerivativeWithinAtValue C γ V s t D ↔
    HasCovariantDerivativeAtValue C γ V t D)

def reparamType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (C : AffineConnectionValue (M := M) I)
    {γ : ℝ → M} {V : (t : ℝ) → TangentSpace I (γ t)} {s r : Set ℝ} {t : ℝ},
  ∀ {φ : ℝ → ℝ} {k : ℝ} {D : TangentSpace I (γ (φ t))},
    HasCovariantDerivativeWithinAtValue C γ V s (φ t) D →
    HasDerivWithinAt φ k r t → MapsTo φ r s →
    HasCovariantDerivativeWithinAtValue C (γ ∘ φ) (fun z => V (φ z)) r t (k • D)

def frameIndependentType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    {γ : ℝ → M} {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t)}
    {s : Set ℝ} {t : ℝ},
  ∀ {U W : Set M}
    {b c : Fin (Module.finrank ℝ E) → SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)}
    (hb : IsSmoothTangentFrameOnValue b U) (hc : IsSmoothTangentFrameOnValue c W),
    IsOpen U → IsOpen W → γ t ∈ U → γ t ∈ W →
    t ∈ s → UniqueDiffWithinAt ℝ s t →
    ∀ {w} {dv dw : Fin (Module.finrank ℝ E) → ℝ},
      HasCurveVelocityWithinAtValue γ s t w →
      (∀ i, HasDerivWithinAt (fun z => hb.coeff i (γ z) (V z)) (dv i) s t) →
      (∀ i, HasDerivWithinAt (fun z => hc.coeff i (γ z) (V z)) (dw i) s t) →
      frameDerivativeValue C hb w (V t) dv = frameDerivativeValue C hc w (V t) dw

def integralAccelerationType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ},
  ∀ (X : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)), t ∈ s →
    HasCurveVelocityWithinAtValue γ s t (X (γ t)) →
    HasCovariantDerivativeWithinAtValue C γ (fun z => X (γ z)) s t (C.cov X X (γ t))

local notation "TS" => SmoothManifolds.TangentData.TangentSpace

/-- Compare the actual derivative graphs with the same pointwise identifications
as the affine connection comparison. The graphs themselves impose first-order
differentiability, so the comparison applies in particular on smooth curves. -/
def comparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
  GeoEleven.GenomeAtlas.Matches a S →
  ∃ (L : ∀ p : M, TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TS S p)
    (F : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) ≃ₗ[ℝ] Field S)
    (A : AffineConnectionValue (M := M) 𝓘(ℝ, E) ≃ Connection (tangentBundle S)),
    (∀ p, GeoEleven.GenomeTangent.Evaluates p (L p)) ∧
    (∀ X p, (F X).val p = L p (X p)) ∧
    (∀ C X Y, F (C.cov X Y) = (A C).cov (F X) (F Y)) ∧
    (∀ (γ : ℝ → M) (s : Set ℝ) (t : ℝ) (v : TangentSpace 𝓘(ℝ, E) (γ t)),
      t ∈ s → (HasCurveVelocityWithinAtValue γ s t v ↔
        P202.CurveConnectionData.HasVelocityWithinAt S γ s t (L (γ t) v))) ∧
    (∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
      (γ : ℝ → M) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t)) (s : Set ℝ)
      (t : ℝ) (D : TangentSpace 𝓘(ℝ, E) (γ t)), t ∈ s → UniqueDiffWithinAt ℝ s t →
      (HasCovariantDerivativeWithinAtValue C γ V s t D ↔
        P202.CurveConnectionData.HasCovariantDerivativeWithinAt
          (A C) γ (fun z => L (γ z) (V z)) s t (L (γ t) D))) ∧
    (∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
      (γ : ℝ → M) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (γ t)) (s : Set ℝ),
      IsOpen s → (IsGeodesicOnValue C γ V s ↔
        P202.GeodesicData.IsGeodesicOn S (A C) s (fun t => ⟨γ t, L (γ t) (V t)⟩)))

/-- Each phase solution of a maximal family is smooth in its time variable on
the solution interval, in every chart that contains its value. -/
def solutionSmoothType : Prop :=
  ∀ {n : ℕ} {M : Type*} [TopologicalSpace M] (S : SmoothManifold n .euclidean M)
    (C : Connection (tangentBundle S))
    (F : SmoothManifolds.MaximalFlowData.CurveFamily (P202.GeodesicData.Phase S)),
    P202.GeodesicData.IsMaximalFamily S C F →
    ∀ w t, t ∈ (F.interval w).carrier →
      ContinuousAt (F.curve w) t ∧
      ∀ d ∈ (P202.GeodesicData.phaseManifold S).smoothStructure.val,
        F.curve w t ∈ d.source →
        ContDiffAt ℝ ∞ (fun z => (d (F.curve w z)).val) t

end Specs.GeoEleven.GenomeCurveDerivative
