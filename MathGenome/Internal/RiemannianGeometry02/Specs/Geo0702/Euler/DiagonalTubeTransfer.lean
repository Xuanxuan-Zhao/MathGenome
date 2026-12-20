import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTube
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerFrameComparison

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo0702.Euler.DiagonalTubeTransfer

open Set Bundle
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.ExponentialData P202.ConvexNormalData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

def radius (g : RiemannianMetric S)
    (w : TotalSpace (Euclidean n) (TangentSpace S)) : ℝ :=
  tangentNorm g w.1 w.2

def tubeMap (h : OpenPartialHomeomorph (Phase S) (M × M))
    (w : TotalSpace (Euclidean n) (TangentSpace S)) : M × M :=
  h ⟨w.1, w.2⟩

/-- The tube in the actual endpoint product atlas. -/
def IsDiagonalTube (g : RiemannianMetric S) (ε : ℝ)
    (h : OpenPartialHomeomorph (Phase S) (M × M))
    (P : SmoothManifold (n + n) .euclidean (M × M)) : Prop :=
  0 < ε ∧
  h.source = {w | tangentNorm g w.1 w.2 < ε} ∧
  h.source ⊆ exponentialDomain (riemannianGeodesicFamilyValue g) ∧
  EqOn h (endpointMap S (riemannianGeodesicFamilyValue g)) h.source ∧
  h.target = endpointMap S (riemannianGeodesicFamilyValue g) '' h.source ∧
  (∀ x : M, h ⟨x, 0⟩ = (x, x) ∧ (x, x) ∈ h.target) ∧
  P.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) ∧
  ManifoldSmoothOn (phaseManifold S).smoothStructure.val (endpointAtlas S) h h.source ∧
  ManifoldSmoothOn (endpointAtlas S) (phaseManifold S).smoothStructure.val h.symm h.target

/-- The transferred form, its restriction to the actual tube, and its diagonal
restriction. The slice inclusions use the same product manifold. -/
def IsDiagonalTubeTransfer (g : RiemannianMetric S) (ε : ℝ)
    (h : OpenPartialHomeomorph (Phase S) (M × M))
    (P : SmoothManifold (n + n) .euclidean (M × M))
    (θ : smoothFormValue (tangentBundle S).totalManifold n)
    (e : smoothFormValue S n) (U : smoothFormValue P n) : Prop :=
  let T := (tangentBundle S).totalManifold
  IsDiagonalTube g ε h P ∧
  sectionSupport U.val ⊆ h.target ∧ (exteriorDerivativeValue P n).toFun U = 0 ∧
  (∃ hD : IsOpen {w | radius g w < ε},
    let D := frameDomainValue T _ hD
    let f : {w | radius g w < ε} → M × M := tubeMap h ∘ Subtype.val
    ∃ hf : IsSmoothMap D.manifold P f,
      (pullbackValue (S := D.manifold) (T := P) f hf n).toFun U =
      (pullbackValue (S := D.manifold) (T := T) Subtype.val D.smooth_inclusion n).toFun θ) ∧
  (∃ hΔ : IsSmoothMap S P (fun x => (x, x)),
    (pullbackValue (S := S) (T := P) (fun x => (x, x)) hΔ n).toFun U = e) ∧
  ∀ x : M, IsSmoothMap S P (fun y => (x, y))

/-- A single tube can be used for every closed form with a smaller support
radius and the stated pullback description near the zero section. -/
def diagonalTubeTransferType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (_hm : 0 < m) (g : RiemannianMetric S),
    _root_.Geo0702.IsClosedManifold S →
    ∃ (ε : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M))
      (P : SmoothManifold ((2*m)+(2*m)) .euclidean (M × M)),
      IsDiagonalTube g ε h P ∧
      let B := tangentBundle S
      let T := B.totalManifold
      ∀ (r₀ r₁ : ℝ), 0 < r₀ → r₀ < r₁ → r₁ < ε →
        ∀ (θ : smoothFormValue T (2*m)) (e : smoothFormValue S (2*m)),
          sectionSupport θ.val ⊆ {w | radius g w ≤ r₁} →
          (exteriorDerivativeValue T (2*m)).toFun θ = 0 →
          (∀ w, radius g w < r₀ → θ.val w =
            ((pullbackValue (S := T) (T := S) TotalSpace.proj B.projection_smooth (2*m)).toFun e).val w) →
          ∃ U : smoothFormValue P (2*m), IsDiagonalTubeTransfer g ε h P θ e U

end Specs.Geo0702.Euler.DiagonalTubeTransfer
