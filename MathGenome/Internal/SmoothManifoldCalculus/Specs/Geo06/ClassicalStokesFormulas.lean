import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryStokes
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormContraction
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.EmbeddedAtlas
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.ClassicalFormulas

/-! The three classical specializations in GEO-06 C05.05.
The ambient Euclidean smooth structure is specified by its global identity
chart. All boundary integrals use the actual outward-first orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Specs.Geo06.ClassicalStokesFormulas

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.FormPullbackData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.GlobalIntegrationData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.BoundaryOrientationData _root_.SmoothManifolds.MetricVolumeData
  _root_.SmoothManifolds.ClassicalIntegralData _root_.SmoothManifolds.ClassicalBoundaryData
  _root_.SmoothManifolds.ClassicalData _root_.SmoothManifolds.EmbeddedData
  Set MeasureTheory
open scoped Topology BigOperators Matrix

local notation "dForm" => Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue
local notation "oint" => Specs.Geo06.OrientedIntegration.integralValue

def standard_ambient_existsType : Prop :=
  ∀ n : ℕ, ∃ T : SmoothManifold n .euclidean (Euclidean n),
    euclideanChart n ∈ T.smoothStructure.val

/-- In full dimension the Euclidean one-form and its coefficient vector have
the same closed support. -/
def one_form_supportType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M] (S : SmoothManifold n a M)
    (J : (p : M) → TangentSpace S p ≃ₗ[ℝ] Euclidean n) (A : M → Euclidean n),
    sectionSupport (euclideanOneForm S (fun p => (J p).toLinearMap) A) = sectionSupport A

/-- In full dimension contraction into standard volume preserves closed support. -/
def flux_form_supportType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M] (S : SmoothManifold (n+1) a M)
    (J : (p : M) → TangentSpace S p ≃ₗ[ℝ] Euclidean (n+1)) (X : M → Euclidean (n+1)),
    sectionSupport (euclideanFluxForm S (fun p => (J p).toLinearMap) X) = sectionSupport X

/-- The flux form is the shared first-slot contraction by the domain field
obtained from the actual ambient tangent identification. -/
def flux_is_contractionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M] (S : SmoothManifold (n+1) a M)
    (C : CotangentBundle S) (J : (p : M) → TangentSpace S p ≃ₗ[ℝ] Euclidean (n+1))
    (X : M → Euclidean (n+1)),
    Specs.Geo06.FormContraction.contractionValue C (fun p => (J p).symm (X p)) (n+1)
      (euclideanVolumeForm S (fun p => (J p).toLinearMap)) =
      euclideanFluxForm S (fun p => (J p).toLinearMap) X

open Specs.D13Unified.Ch21.Collar (RegularEmbeddedLoop realLift)
open Specs.D13Unified.Ch21.SmoothJordan (TwoComponents regularLoopMap)
open Specs.D13Unified.Ch21.IndexProperties (index circleLoop)

/-- The ordinary winding convention, even for a compact boundary component
of a noncompact domain. The outer case occupies the bounded Jordan side
locally and has index +1 there. The inner case occupies the unbounded side
locally and has index -1 on the bounded side. -/
def planar_boundary_windingType : Prop :=
  ∀ {a : ModelKind} (T : SmoothManifold 2 .euclidean (Euclidean 2)),
    euclideanChart 2 ∈ T.smoothStructure.val →
    ∀ (d : Set (Euclidean 2)) (S : SmoothManifold 2 a d),
    _root_.SmoothManifolds.RegularDomainData.IsRegularDomain T d S →
    ∃ (B : SmoothManifold 1 .euclidean (intrinsicBoundary S))
      (J : (p : d) → TangentSpace S p ≃ₗ[ℝ] Euclidean 2)
      (K : (p : intrinsicBoundary S) → TangentSpace B p →ₗ[ℝ] TangentSpace S p.val)
      (o : Orientation S) (b : Orientation B),
      IsNaturalBoundary S B ∧
      (∀ p, IsEuclideanDifferential S T Subtype.val p (J p).toLinearMap) ∧
      (∀ p v, IsPositive (o.val p) v ↔
        0 < standardAmbientDet 2 (exteriorPower.map 2 (J p).toLinearMap v)) ∧
      IsInducedOrientation o b ∧
      (∀ p, IsDifferential B S Subtype.val p (K p)) ∧
      ∀ p : intrinsicBoundary S, IsCompact (connectedComponent p) →
        ∃ (γ : Specs.D13Unified.Ch21.Collar.Circle → ℂ) (hγ : RegularEmbeddedLoop γ),
          range γ = planeComplexEquiv ''
            ((fun q : intrinsicBoundary S => q.val.val) '' connectedComponent p) ∧
          (∀ t : ℝ, ∃ (q : intrinsicBoundary S) (w : TangentSpace B q),
            q ∈ connectedComponent p ∧ realLift γ t = planeComplexEquiv q.val.val ∧
            HasDerivAt (realLift γ) (planeComplexEquiv (J q.val (K q w))) t ∧
            IsPositive (b.val q) (exteriorPower.ιMulti ℝ 1 ![w])) ∧
          ∃ Ω E N : Set ℂ,
            TwoComponents (range γ)ᶜ Ω E ∧
            IsOpen Ω ∧ IsOpen E ∧ IsPathConnected Ω ∧ IsPathConnected E ∧
            Bornology.IsBounded Ω ∧ ¬ Bornology.IsBounded E ∧
            frontier Ω = range γ ∧ frontier E = range γ ∧
            IsOpen N ∧ range γ ⊆ N ∧
            (∀ z ∈ E, index (circleLoop (regularLoopMap γ hγ)) z = 0) ∧
            (((planeComplexEquiv '' d) ∩ N = N ∩ closure Ω ∧
                ∀ z ∈ Ω, index (circleLoop (regularLoopMap γ hγ)) z = 1) ∨
             ((planeComplexEquiv '' d) ∩ N = N ∩ closure E ∧
                ∀ z ∈ Ω, index (circleLoop (regularLoopMap γ hγ)) z = -1))

/-- Green's formula on any smooth regular planar domain. The coefficient
functions admit local ambient C¹ extensions, and the closed support of their
pair is the closed support of P dx + Q dy on the domain. The positive direction
is characterized by the domain interior lying to its left. -/
def green_theoremType : Prop :=
  ∀ {a : ModelKind} (T : SmoothManifold 2 .euclidean (Euclidean 2)),
    euclideanChart 2 ∈ T.smoothStructure.val →
    ∀ (d : Set (Euclidean 2)) (S : SmoothManifold 2 a d),
    _root_.SmoothManifolds.RegularDomainData.IsRegularDomain T d S →
    ∀ (P Q : d → ℝ), LocallyContDiffOn 1 d P → LocallyContDiffOn 1 d Q →
    let A : d → Euclidean 2 := fun p => ![P p, Q p]
    let f : d → ℝ := fun p =>
      partialWithin d (extendVector d A) p.val 0 1 -
        partialWithin d (extendVector d A) p.val 1 0
    ∃ (C : CotangentBundle S)
      (B : SmoothManifold 1 .euclidean (intrinsicBoundary S))
      (J : (p : d) → TangentSpace S p ≃ₗ[ℝ] Euclidean 2)
      (K : (p : intrinsicBoundary S) → TangentSpace B p →ₗ[ℝ] TangentSpace S p.val)
      (o : Orientation S) (b : Orientation B),
      IsNaturalBoundary S B ∧
      (∀ p, IsEuclideanDifferential S T Subtype.val p (J p).toLinearMap) ∧
      (∀ p v, IsPositive (o.val p) v ↔
        0 < standardAmbientDet 2 (exteriorPower.map 2 (J p).toLinearMap v)) ∧
      IsInducedOrientation o b ∧
      (∀ p, IsDifferential B S Subtype.val p (K p)) ∧
      (∀ p (w : TangentSpace B p),
        IsPositive (b.val p) (exteriorPower.ιMulti ℝ 1 ![w]) ↔
          ∀ᶠ t in 𝓝[>] (0 : ℝ),
            p.val.val + t • rotateLeft (J p.val (K p w)) ∈ interior d) ∧
      let ω := euclideanOneForm S (fun p => (J p).toLinearMap) A
      let V := euclideanVolumeForm S (fun p => (J p).toLinearMap)
      let Jb := fun p => (J p.val).toLinearMap.comp (K p)
      dForm C 1 ω = scalarVolume f V ∧
      (IsCompact (sectionSupport ω) →
        Integrable (extendScalar d f) ∧
        ∃ (η : CompactTopForm S) (β : CompactTopForm B),
          η.field = scalarVolume f V ∧
          β.field = euclideanOneForm B Jb (fun p => A p.val) ∧
          oint o η = (∫ x in d, extendScalar d f x) ∧
          (∫ x in d, extendScalar d f x) = oint b β ∧
          ∀ (s : SignedCharts B), RepresentsSignedCharts b.val s →
          ∀ (F : FiberCoordinates B) {ι : Type}
            (c : ι → ModelChart 1 .euclidean (intrinsicBoundary S))
            (hc : ∀ i, c i ∈ B.smoothStructure.val) (ρ : ι → intrinsicBoundary S → ℝ),
            IsLocalization c ρ β →
            (∫ x in d, extendScalar d f x) =
              ∑ᶠ i, ∫ x, lineIntegrand s F (c i) (hc i) Jb
                (fun p => ρ i p • A p.val) x)

/-- Compact planar domains have the usual signed winding on each actual
boundary component, as well as the Green integral with its boundary
orientation. The winding sign is +1 on the bounded side for an outer
component and -1 there for an inner component. -/
abbrev green_compact_domainType : Prop :=
  Specs.SmoothManifolds.Integration.ClassicalFormulas.green_theoremType

/-- The divergence and flux formula for a smooth regular Euclidean domain.
The support condition is on the first-slot contraction form on the domain.
The boundary area comes from the metric induced by the actual inclusion. -/
def divergence_theoremType : Prop :=
  ∀ {n : ℕ} {a : ModelKind}
    (T : SmoothManifold (n+1) .euclidean (Euclidean (n+1))),
    euclideanChart (n+1) ∈ T.smoothStructure.val →
    ∀ (d : Set (Euclidean (n+1))) (S : SmoothManifold (n+1) a d),
    _root_.SmoothManifolds.RegularDomainData.IsRegularDomain T d S →
    ∀ X : d → Euclidean (n+1), LocallyContDiffOn 1 d X →
    ∃ (C : CotangentBundle S) (G : DomainGeometry T d S),
      let J := fun p => (G.ambient p).toLinearMap
      let ω := euclideanFluxForm S J X
      let f : d → ℝ := fun p => divergenceWithin d (extendVector d X) p.val
      let V := euclideanVolumeForm S J
      let flux : intrinsicBoundary S → ℝ := fun p => X p.val ⬝ᵥ G.normal p
      dForm C n ω = scalarVolume f V ∧
      pullbackField G.boundary S Subtype.val G.inclusion ω =
        scalarVolume flux G.area.field ∧
      (IsCompact (sectionSupport ω) →
        Integrable (extendScalar d f) ∧
        ∃ (η : CompactTopForm S) (β : CompactTopForm G.boundary),
          η.field = scalarVolume f V ∧ β.field = scalarVolume flux G.area.field ∧
          oint G.orientation η = (∫ x in d, extendScalar d f x) ∧
          (∫ x in d, extendScalar d f x) = oint G.boundaryOrientation β ∧
          ∀ (F : FiberCoordinates G.boundary) {ι : Type}
            (c : ι → ModelChart n .euclidean (intrinsicBoundary S))
            (hc : ∀ i, c i ∈ G.boundary.smoothStructure.val) (ρ : ι → intrinsicBoundary S → ℝ),
            IsLocalization c ρ β →
            (∫ x in d, extendScalar d f x) =
              ∑ᶠ i, ∫ x, surfaceIntegrand
                (fun p => (G.ambient p.val).toLinearMap.comp (G.inclusion p)) F (c i) (hc i)
                (fun p => ρ i p * flux p) x)

open Specs.D04.C01.EuclideanInterfaces.Model (E)

/-- The smooth structure induced by embedded parametrizations makes the
actual inclusion a smooth embedding, with the original subspace topology. -/
def induced_inclusion_embeddingType : Prop :=
  ∀ {n N : ℕ} {a : ModelKind} {M : Set (E N)} (S : SmoothManifold n a M),
    _root_.SmoothManifolds.EmbeddedAtlasData.IsInducedSmoothStructure S →
    ∀ (T : SmoothManifold N .euclidean (Euclidean N)),
      euclideanChart N ∈ T.smoothStructure.val →
      _root_.SmoothManifolds.MapClassData.IsSmoothEmbedding S T
        (_root_.SmoothManifolds.EmbeddedCalculusData.ambientInclusion M)

/-- Curl/circulation on an actual embedded surface. Its intrinsic orientation
determines its unit normal via the cross product, and restricts to the
outward-first orientation on its natural boundary. -/
def surface_stokesType : Prop :=
  ∀ {a : ModelKind} {M : Type} [TopologicalSpace M] (S : SmoothManifold 2 a M)
    (T : SmoothManifold 3 .euclidean (Euclidean 3)) (j : M → Euclidean 3),
    euclideanChart 3 ∈ T.smoothStructure.val → _root_.SmoothManifolds.MapClassData.IsSmoothEmbedding S T j →
    ∀ (o : Orientation S) (U : Set (Euclidean 3)), IsOpen U → MapsTo j univ U →
    ∀ A : Euclidean 3 → Euclidean 3, ContDiffOn ℝ 1 A U →
    ∃ (C : CotangentBundle S) (D : FormBundle C 2)
      (J : (p : M) → TangentSpace S p →ₗ[ℝ] Euclidean 3)
      (B : SmoothManifold 1 .euclidean (intrinsicBoundary S)) (b : Orientation B)
      (K : (p : intrinsicBoundary S) → TangentSpace B p →ₗ[ℝ] TangentSpace S p.val)
      (g : Metric C) (vol : Form D) (ν : M → Euclidean 3),
      (∀ p, IsEuclideanDifferential S T j p (J p)) ∧
      IsNaturalBoundary S B ∧ IsInducedOrientation o b ∧
      (∀ p, IsDifferential B S Subtype.val p (K p)) ∧
      (∀ p, metricForm g p = euclideanPullback (V := TangentSpace S p) (J p)) ∧ IsMetricVolume g o vol ∧
      _root_.SmoothManifolds.FrameData.VectorSmooth S.smoothStructure.val ν ∧
      (∀ p, ν p ⬝ᵥ ν p = 1 ∧ ∀ v, ν p ⬝ᵥ J p v = 0) ∧
      (∀ p u v, J p u ⨯₃ J p v =
        pairing p (vol.field p) (exteriorPower.ιMulti ℝ 2 ![u,v]) • ν p) ∧
      let ω := euclideanOneForm S J (fun p => A (j p))
      let f : M → ℝ := fun p => curlWithin univ A (j p) ⬝ᵥ ν p
      let Jb := fun p => (J p.val).comp (K p)
      let βfield := euclideanOneForm B Jb (fun p => A (j p.val))
      HasExteriorDerivative C ω (scalarVolume f vol.field) ∧
      (∀ p (v : Fin 2 → TangentSpace S p),
        extDeriv (oneForm A) (j p) (fun i => J p (v i)) =
          evaluate (TangentSpace S p) 2 ((scalarVolume f vol.field) p) v) ∧
      pullbackField B S Subtype.val K ω = βfield ∧
      (∀ p (w : TangentSpace B p),
        evaluate (TangentSpace B p) 1 (βfield p) ![w] = A (j p.val) ⬝ᵥ Jb p w) ∧
      (IsCompact (sectionSupport ω) →
        ∃ (η : CompactTopForm S) (β : CompactTopForm B),
          η.field = scalarVolume f vol.field ∧ β.field = βfield ∧ oint o η = oint b β ∧
          ∀ (Fs : FiberCoordinates S) (Fb : FiberCoordinates B)
            (s : SignedCharts B), RepresentsSignedCharts b.val s →
          ∀ {ι κ : Type} (c : ι → ModelChart 2 a M)
            (hc : ∀ i, c i ∈ S.smoothStructure.val) (ρ : ι → M → ℝ), IsLocalization c ρ η →
          ∀ (d : κ → ModelChart 1 .euclidean (intrinsicBoundary S))
            (hd : ∀ i, d i ∈ B.smoothStructure.val) (σ : κ → intrinsicBoundary S → ℝ),
            IsLocalization d σ β →
            (∑ᶠ i, ∫ x, surfaceIntegrand J Fs (c i) (hc i) (fun p => ρ i p * f p) x) =
            ∑ᶠ i, ∫ x, lineIntegrand s Fb (d i) (hd i) Jb
              (fun p => σ i p • A (j p.val)) x)

abbrev green_formType := Specs.SmoothManifolds.Integration.ClassicalFormulas.green_formType
abbrev divergence_formType := Specs.SmoothManifolds.Integration.ClassicalFormulas.divergence_formType
abbrev curl_formType := Specs.SmoothManifolds.Integration.ClassicalFormulas.curl_formType

end Specs.Geo06.ClassicalStokesFormulas
