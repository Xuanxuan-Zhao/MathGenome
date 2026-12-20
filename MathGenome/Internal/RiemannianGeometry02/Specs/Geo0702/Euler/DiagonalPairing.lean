import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalForm
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ProductIntegration

/-! Pairing with the cutoff form of the diagonal in de Rham cohomology. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo0702.Euler.DiagonalPairing

open Set
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.OrientationData
open P202.GeodesicData P202.MetricData P202.LeviCivitaData P202.ExponentialData P202.ConvexNormalData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm)
open Specs.Geo0702.Euler.DiagonalForm
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.ProductIntegration

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold d .euclidean M} {P : SmoothManifold (d+d) .euclidean (M × M)}

abbrev ClosedForm (R : SmoothManifold d .euclidean M) (k : ℕ) :=
  ↥((canonicalCalculusValue R).val.closed k)

/-- The product `[U] ∧ η` in the grading used by first-projection integration. -/
def wedgeWithDiagonal (U : ClosedForm P d) (k : ℕ)
    (η : deRhamValue P (Int.ofNat k)) : deRhamValue P (Int.ofNat (k+d)) :=
  cast (congrArg (fun i => deRhamValue P (Int.ofNat i)) (Nat.add_comm d k))
    ((deRhamAlgebraValue P).val.mul (Int.ofNat d) (Int.ofNat k)
      (deRhamClassValue P d U) η)

/-- The cohomological pushforward, the complementary-degree integral, and
the induced identity on the second-factor classes. -/
def IsDiagonalPairing (hP : IsOrdinaryProduct S S P) (o : Orientation S)
    (I : ProjectionIntegration hP o) (U : ClosedForm P d)
    (hΔ : IsSmoothMap S P (fun x : M => (x,x))) : Prop :=
  (∀ (k : ℕ) (η : deRhamValue P (Int.ofNat k)),
    I.classes k (wedgeWithDiagonal U k η) =
      deRhamPullbackValue (S := S) (T := P) (fun x : M => (x,x)) hΔ (Int.ofNat k) η) ∧
  (∀ η : ClosedForm P d,
    let ω := wedgeValue U.val η.val
    let β := (pullbackValue (S := S) (T := P) (fun x : M => (x,x)) hΔ d).toFun η.val
    ∃ (hω : IsCompact (sectionSupport ω.val)) (hβ : IsCompact (sectionSupport β.val)),
      integrateValue (productOrientationValue hP o o).val ω hω = integrateValue o β hβ) ∧
  (∀ (k : ℕ) (α : deRhamValue S (Int.ofNat k)),
    I.classes k (wedgeWithDiagonal U k
      (deRhamPullbackValue (S := P) (T := S) (@Prod.snd M M) hP.1.2.1 (Int.ofNat k) α)) = α)

/-- The diagonal class is represented by the normalized cutoff form on the
endpoint tube. Its smooth structure is identified with the generating product
structure by the smooth identity. -/
def diagonalPairingType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S),
    _root_.Geo0702.IsClosedManifold S →
    ∃ (P₀ P : SmoothManifold ((2*m)+(2*m)) .euclidean (M × M))
      (hP : IsOrdinaryProduct S S P)
      (hId : IsSmoothMap P P₀ id)
      (hΔ : IsSmoothMap S P (fun x : M => (x,x)))
      (I : ProjectionIntegration hP o)
      (ε : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M))
      (e : smoothFormValue S (2*m))
      (U₀ : smoothFormValue P₀ (2*m)) (U : ClosedForm P (2*m)),
      0 < ε ∧
      h.source = {w | tangentNorm g w.1 w.2 < ε} ∧
      h.source ⊆ exponentialDomain (riemannianGeodesicFamilyValue g) ∧
      EqOn h (endpointMap S (riemannianGeodesicFamilyValue g)) h.source ∧
      P₀.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) ∧
      P.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) ∧
      sectionSupport U₀.val ⊆ h.target ∧
      (∃ (b : _root_.Geo0702.FrameData.BundleOrientation (P202.ConnectionData.tangentBundle S))
        (hC : _root_.Geo0702.BundleData.IsMetricCompatible (leviCivitaConnectionValue g) g.form),
        MatchesOrientation o b ∧ IsEulerForm hm g b (leviCivitaConnectionValue g) hC e) ∧
      U.val = (pullbackValue (S := P) (T := P₀) id hId (2*m)).toFun U₀ ∧
      (pullbackValue (S := S) (T := P) (fun x : M => (x,x)) hΔ (2*m)).toFun U.val = e ∧
      (∀ x : M, ∃ hf : IsSmoothMap S P (fun y : M => (x,y)),
        let β := (pullbackValue (S := S) (T := P) (fun y : M => (x,y)) hf (2*m)).toFun U.val
        ∃ hc : IsCompact (sectionSupport β.val), integrateValue o β hc = 1) ∧
      I.fiber_orientation ∧ I.base_first ∧ I.evaluation ∧ I.commutes ∧ I.edge ∧
      I.projection ∧ I.top ∧ I.class_apply ∧ IsDiagonalPairing hP o I U hΔ

end Specs.Geo0702.Euler.DiagonalPairing
