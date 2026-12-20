import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.BoundaryCones
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Normal
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.IrrationalLine
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.ProductsAndSigns
import Mathlib.LinearAlgebra.Quotient.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Euler.DiagonalTube

open Set Filter
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.ProductData SmoothManifolds.OrientationData
  SmoothManifolds.OrientationProductData
open P202.GeodesicData P202.ExponentialData P202.MetricData P202.ConvexNormalData
open Specs.Geo0702.Core.Geodesics
open scoped Topology
open scoped SmoothManifolds.BoundaryConeData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

noncomputable def timeAtlas {X : Type u} [TopologicalSpace X]
    (A : Set (ModelChart n .euclidean X)) :
    Set (ModelChart (1 + n) .euclidean (ℝ × X)) :=
  productAtlas ⟨SmoothManifolds.appendCoordinates 1 n, by simp [modelSet]⟩
    SmoothManifolds.IrrationalLineData.realAtlas A

/-- Radial contraction in the tangent bundle, defined for all real times. -/
def scale {S : SmoothManifold n .euclidean M} (t : ℝ) (w : Phase S) : Phase S :=
  ⟨w.1, t • w.2⟩

/-- The radius is uniform over the full compact base, including disconnected
or empty bases. Smoothness in time is tested in ambient charts at both ends. -/
def DiagonalTubeExists : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S), _root_.Geo0702.IsClosedManifold S →
    ∃ (ε : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M)),
      let F := riemannianGeodesicFamilyValue g
      let A := endpointAtlas S
      let B := (phaseManifold S).smoothStructure.val
      let H : ℝ × (M × M) → M × M := fun z => h (scale z.1 (h.symm z.2))
      let R : M × M → M × M := fun z => (z.1, z.1)
      0 < ε ∧
      h.source = {w | tangentNorm g w.1 w.2 < ε} ∧
      h.source ⊆ exponentialDomain F ∧
      EqOn h (endpointMap S F) h.source ∧
      h.target = endpointMap S F '' h.source ∧
      (∀ p : M, h ⟨p, 0⟩ = (p, p) ∧ (p, p) ∈ h.target) ∧
      ManifoldSmoothOn B A h h.source ∧ ManifoldSmoothOn A B h.symm h.target ∧
      ManifoldSmoothOn A A R h.target ∧
      ManifoldSmoothOn (timeAtlas A) A H (Icc 0 1 ×ˢ h.target) ∧
      MapsTo H (Icc 0 1 ×ˢ h.target) h.target ∧
      (∀ z ∈ h.target, H (0, z) = R z ∧ H (1, z) = z) ∧
      ∀ (p : M) (t : ℝ), H (t, (p, p)) = (p, p)

/-- The two-point map differentiates, in the same chart at both endpoints,
to the shear from base and vertical coordinates to the two endpoint coordinates. -/
def DiagonalTubeDerivative : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val), p ∈ e.source →
    let F := riemannianGeodesicFamilyValue g
    let b := (tangentStructure S).chart e he
    let A := (tangentStructure S).productCoordinates.linearEquiv
    ∃ K : (Euclidean n × Euclidean n) → (Euclidean n × Euclidean n),
      HasFDerivAt K
        ((ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean n)).prod
          (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean n) +
            ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean n))) ((e p).val, 0) ∧
      (fun w : Phase S => K (A.symm (b w).val)) =ᶠ[𝓝 (⟨p, 0⟩ : Phase S)]
        (fun w => ((e w.1).val, (e (exponential F w)).val))

/-- The normal quotient is the quotient by the diagonal tangent space.
The splitting used to read off its orientation lists the diagonal tangent
directions first and the normal lifts second. The unit determinant says that
this ordered splitting gives the product orientation. -/
def DiagonalNormalOrientation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (p : M),
    let Δ := LinearMap.range (LinearMap.id.prod
      (LinearMap.id : TangentSpace S p →ₗ[ℝ] TangentSpace S p))
    ∃ (N : ((TangentSpace S p × TangentSpace S p) ⧸ Δ) ≃ₗ[ℝ] TangentSpace S p)
      (L : (TangentSpace S p × TangentSpace S p) ≃ₗ[ℝ] (TangentSpace S p × TangentSpace S p)),
      (∀ v w : TangentSpace S p, N (Δ.mkQ (v, w)) = w - v) ∧
      (∀ v w : TangentSpace S p, L (v, w) = (v, v + w)) ∧
      LinearMap.det L.toLinearMap = (1 : ℝ) ∧
      (∀ r : Module.Ray ℝ (⋀[ℝ]^(n+n) (TangentSpace S p × TangentSpace S p)),
        Module.Ray.map (determinantMap (n+n) L) r = r) ∧
      ∀ o : Orientation S,
        ∃ r : Module.Ray ℝ (⋀[ℝ]^n ((TangentSpace S p × TangentSpace S p) ⧸ Δ)),
          Module.Ray.map (determinantMap n N) r = o.val p

end Specs.Geo0702.Euler.DiagonalTube
