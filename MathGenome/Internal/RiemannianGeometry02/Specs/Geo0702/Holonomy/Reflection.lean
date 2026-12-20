import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialJacobi
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SecondBianchi

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.Reflection

open Set
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurvatureData P202.MetricData P202.GeodesicData
  P202.ExponentialData P202.ExponentialJacobiData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- A representative of the geodesic reflection, used on the source of the
normal chart. The chart writes a point as the exponential of a tangent vector. -/
def geodesicReflectionValue (F : CurveFamily (Phase S)) (p : M)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (c : ModelChart n .euclidean M)
    (q : M) : M :=
  fiberExponential F p (-(E.symm (c q).val))

/-- A fixed point with tangent map equal to negative identity. -/
def HasReflectionCenterValue (f : M → M) (p : M) : Prop :=
  ∃ h : f p = p, IsDifferential S S f p
    ((castTangent S h).symm.toLinearMap.comp
      (LinearMap.lsmul ℝ (TangentSpace S p) (-1)))

/-- The actual geodesic reflection is an isometric diffeomorphism of the
normal ball. Smoothness of the inverse follows from the same smoothness
clause because the map is its own inverse there. -/
noncomputable def IsLocalIsometricReflectionValue (g : RiemannianMetric S) (p : M)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (r : ℝ)
    (c : ModelChart n .euclidean M) : Prop :=
  IsOrthonormalCoordinates g p E ∧
  IsNormalChart g (Core.Geodesics.riemannianGeodesicFamilyValue g) p E r c ∧
  let s := geodesicReflectionValue (Core.Geodesics.riemannianGeodesicFamilyValue g) p E c
  MapsTo s c.source c.source ∧ EqOn (s ∘ s) id c.source ∧
  ManifoldSmoothOn S.smoothStructure.val S.smoothStructure.val s c.source ∧
  ∀ q ∈ c.source, ∃ L : TangentSpace S q →ₗ[ℝ] TangentSpace S (s q),
    IsDifferential S S s q L ∧
      ∀ v w, pairing g (s q) (L v) (L w) = pairing g q v w

/-- Local isometric reflection at the specified point on some normal ball. -/
noncomputable def HasLocalIsometricReflectionValue (g : RiemannianMetric S) (p : M) : Prop :=
  ∃ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (r : ℝ)
    (c : ModelChart n .euclidean M), IsLocalIsometricReflectionValue g p E r c

/-- A global isometric diffeomorphism extending the geodesic reflection at p. -/
noncomputable def IsGlobalIsometricReflectionValue (g : RiemannianMetric S) (p : M)
    (s : Diffeomorph S.smoothStructure.val S.smoothStructure.val) : Prop :=
  Core.Metric.isometryValue g g s ∧ HasReflectionCenterValue (S := S) s.toEquiv p ∧
    ∃ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (r : ℝ)
      (c : ModelChart n .euclidean M),
      IsOrthonormalCoordinates g p E ∧
      IsNormalChart g (Core.Geodesics.riemannianGeodesicFamilyValue g) p E r c ∧
      EqOn s.toEquiv
        (geodesicReflectionValue (Core.Geodesics.riemannianGeodesicFamilyValue g) p E c)
        c.source

/-- The global isometric reflection also squares to the identity everywhere. -/
noncomputable def IsGlobalInvolutiveReflectionValue (g : RiemannianMetric S) (p : M)
    (s : Diffeomorph S.smoothStructure.val S.smoothStructure.val) : Prop :=
  IsGlobalIsometricReflectionValue g p s ∧ Function.Involutive s.toEquiv

/-- Vanishing of the induced covariant derivative of the curvature tensor. -/
noncomputable def HasParallelCurvatureValue (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) : Prop :=
  ∀ p : M, P202.SecondBianchiData.covariantDerivative C R p = 0

def geodesicReflectionType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold n .euclidean M} →
  CurveFamily (Phase S) → (p : M) → (TangentSpace S p ≃ₗ[ℝ] Euclidean n) → ModelChart n .euclidean M → M → M

def HasReflectionCenterType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold n .euclidean M} →
  (M → M) → M → Prop

def IsLocalIsometricReflectionType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold n .euclidean M} →
  RiemannianMetric S → (p : M) → (TangentSpace S p ≃ₗ[ℝ] Euclidean n) → ℝ → ModelChart n .euclidean M → Prop

def HasLocalIsometricReflectionType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold n .euclidean M} →
  RiemannianMetric S → M → Prop

def IsGlobalIsometricReflectionType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold n .euclidean M} →
  RiemannianMetric S → M → Diffeomorph S.smoothStructure.val S.smoothStructure.val → Prop

def IsGlobalInvolutiveReflectionType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold n .euclidean M} →
  RiemannianMetric S → M → Diffeomorph S.smoothStructure.val S.smoothStructure.val → Prop

def HasParallelCurvatureType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] → {S : SmoothManifold n .euclidean M} →
  Connection (tangentBundle S) → CurvatureTensor S → Prop

def GeodesicReflectionExponential : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {F : CurveFamily (Phase S)} {p : M}
    {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {r : ℝ} {c : ModelChart n .euclidean M},
    IsNormalChart g F p E r c →
    ∀ v : TangentSpace S p, tangentNorm g p v < r →
      (⟨p, -v⟩ : Phase S) ∈ exponentialDomain F ∧
        geodesicReflectionValue F p E c (fiberExponential F p v) =
          fiberExponential F p (-v)

def GeodesicReflectionOnNormalBall : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {F : CurveFamily (Phase S)} {p : M}
    {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {r : ℝ} {c : ModelChart n .euclidean M},
    IsNormalChart g F p E r c →
    let s := geodesicReflectionValue F p E c
    MapsTo s c.source c.source ∧ EqOn (s ∘ s) id c.source ∧
      ManifoldSmoothOn S.smoothStructure.val S.smoothStructure.val s c.source ∧
      HasReflectionCenterValue (S := S) s p

end Specs.Geo0702.Holonomy.Reflection
