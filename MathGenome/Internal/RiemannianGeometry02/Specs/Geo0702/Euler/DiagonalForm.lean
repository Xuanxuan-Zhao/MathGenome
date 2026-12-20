import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularPeriod
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTube
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.FrameCurvature
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RiemannianVolume

/-! A compactly supported diagonal form with the normal orientation given by
the second endpoint minus the first. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo0702.Euler.DiagonalForm

open Set Bundle
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.OrientationData
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.GeodesicData P202.ExponentialData P202.ConvexNormalData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.PfaffianAlgebra Specs.Geo0702.Euler.AngularForm
open Specs.Geo0702.Euler.AngularPeriod (angularDomain spherePeriod IsPositiveOrthonormalBasis)
open _root_.SmoothManifolds.ExteriorData (evaluate)
open _root_.Specs.Geo06.DifferentialForms (scalarEquivValue)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- Transport of a positive ordered frame to its positive determinant vector. -/
def MatchesOrientation (o : Orientation S) (b : BundleOrientation (tangentBundle S)) : Prop :=
  ∀ (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
    e.orientation = b.fiber p ↔
      IsPositive (o.val p) (exteriorPower.ιMulti ℝ n e)

/-- The radius function on the total space of the connection's tangent bundle. -/
def radius (g : RiemannianMetric S)
    (w : TotalSpace (Euclidean n) (TangentSpace S)) : ℝ :=
  tangentNorm g w.1 w.2

/-- The tubular map, regarded as a map on the realized tangent bundle.
The target and inverse are those of the actual endpoint tube. -/
def tubeMap (h : OpenPartialHomeomorph (Phase S) (M × M))
    (w : TotalSpace (Euclidean n) (TangentSpace S)) : M × M :=
  h ⟨w.1, w.2⟩

/-- The cutoff form before and after transfer to the product. -/
def CutoffConstruction {m : ℕ} {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S) (e : smoothFormValue S (2*m))
    {h0 : IsOpen (nonzeroSet (2*m) (TangentSpace S))}
    (hp : IsSmoothMap (angularDomain (tangentBundle S) h0) S
      (projection (r := 2*m) (E := TangentSpace S)))
    (ψ : smoothFormValue (angularDomain (tangentBundle S) h0) (2*m-1)) : Prop :=
  let B := tangentBundle S
  let T := B.totalManifold
  let T₀ := angularDomain B h0
  let p := projection (r := 2*m) (E := TangentSpace S)
  ∃ (ε r₀ r₁ : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M))
    (P : SmoothManifold ((2*m)+(2*m)) .euclidean (M × M))
    (χ : ℝ → ℝ) (ρ : smoothFormValue T 0) (θ : smoothFormValue T (2*m))
    (U : smoothFormValue P (2*m)),
    0 < r₀ ∧ r₀ < r₁ ∧ r₁ < ε ∧
    h.source = {w | tangentNorm g w.1 w.2 < ε} ∧
    h.source ⊆ exponentialDomain (riemannianGeodesicFamilyValue g) ∧
    EqOn h (endpointMap S (riemannianGeodesicFamilyValue g)) h.source ∧
    P.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) ∧
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
    (∀ r, 0 ≤ r → r ≤ r₀ → χ r = 1) ∧ (∀ r ≥ r₁, χ r = 0) ∧
    (scalarEquivValue T).toFun ρ.val = χ ∘ radius g ∧
    let α : smoothFormValue T (2*m) := (pullbackValue (S := T) (T := S) TotalSpace.proj B.projection_smooth (2*m)).toFun e
    (∀ w, radius g w < r₀ → θ.val w = α.val w) ∧
    (∀ w, r₁ ≤ radius g w → θ.val w = 0) ∧
    (let j := (frameDomainValue T (nonzeroSet (2*m) (TangentSpace S)) h0).smooth_inclusion
     let ρ₀ := (pullbackValue (S := T₀) (T := T) Subtype.val j 0).toFun ρ
     (pullbackValue (S := T₀) (T := T) Subtype.val j (2*m)).toFun θ =
       cast (congrArg (smoothFormValue T₀) (Nat.zero_add (2*m)))
         (wedgeValue (S := T₀) ρ₀ ((pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e)) -
       cast (congrArg (smoothFormValue T₀) (by omega : 1+(2*m-1) = 2*m))
         (wedgeValue (S := T₀) ((exteriorDerivativeValue T₀ 0).toFun ρ₀) ψ)) ∧
    (exteriorDerivativeValue T (2*m)).toFun θ = 0 ∧
    sectionSupport U.val ⊆ h.target ∧ (exteriorDerivativeValue P (2*m)).toFun U = 0 ∧
    (∃ hD : IsOpen ({w | radius g w < ε} : Set (TotalSpace (Euclidean (2*m)) (TangentSpace S))),
      let D := frameDomainValue T _ hD
      let f : {w | radius g w < ε} → M × M := tubeMap h ∘ Subtype.val
      ∃ hf : IsSmoothMap D.manifold P f,
        (pullbackValue (S := D.manifold) (T := P) f hf (2*m)).toFun U = (pullbackValue (S := D.manifold) (T := T) Subtype.val D.smooth_inclusion (2*m)).toFun θ) ∧
    (∃ hΔ : IsSmoothMap S P (fun x => (x,x)),
      (pullbackValue (S := S) (T := P) (fun x => (x,x)) hΔ (2*m)).toFun U = e) ∧
    ∀ x : M,
      ∃ hf : IsSmoothMap S P (fun y => (x,y)),
        let β := (pullbackValue (S := S) (T := P) (fun y => (x,y)) hf (2*m)).toFun U
        ∃ hc : IsCompact (sectionSupport β.val), integrateValue o β hc = 1

def diagonalFormType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S),
    _root_.Geo0702.IsClosedManifold S →
    let C := leviCivitaConnectionValue g
    let B := tangentBundle S
    ∃ (b : BundleOrientation B)
      (hC : _root_.Geo0702.BundleData.IsMetricCompatible C g.form)
      (e : smoothFormValue S (2*m)),
      MatchesOrientation o b ∧ IsEulerForm hm g b C hC e ∧
      ∃ (h0 : IsOpen (nonzeroSet (2*m) (TangentSpace S)))
        (hp : IsSmoothMap (angularDomain B h0) S
          (projection (r := 2*m) (E := TangentSpace S)))
        (ψ : smoothFormValue (angularDomain B h0) (2*m-1)),
        let T₀ := angularDomain B h0
        let p := projection (r := 2*m) (E := TangentSpace S)
        cast (congrArg (smoothFormValue T₀) (by omega : (2*m-1)+1 = 2*m))
          ((exteriorDerivativeValue T₀ (2*m-1)).toFun ψ) = -((pullbackValue p hp (2*m)).toFun e) ∧
        (∀ x : M, (∃ q, IsPositiveOrthonormalBasis g b x q) ∧
          ∀ q, IsPositiveOrthonormalBasis g b x q → spherePeriod (hU := h0) hm g x q ψ) ∧
        CutoffConstruction hm g o e hp ψ

/-- Evaluation of the curvature matrix of the same local connection used to
define the Euler form. The row index is the output coefficient. -/
def curvatureConventionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (o : BundleOrientation (tangentBundle S))
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (V : Set M) (hV : IsOpen V) (b : LocalFrame (tangentBundle S) V hV),
      isPositiveOrthonormalValue g o b →
      let O := frameDomainValue S V hV
      ∀ (x : V) (X : Fin 2 → TangentSpace O.manifold x) (i j : Fin n),
        let L := _root_.SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion x
        evaluate (TangentSpace O.manifold x) 2
          ((curvatureMatrixValue (connectionMatrixValue C b) i j).val x) X =
          pairing g x.val (R.val x.val (L (X 0)) (L (X 1)) (b.basis x j)) (b.basis x i)

/-- The surface identity as an equality of evaluations of two-forms.
The value of K is computed on the orthonormal frame in the original metric. -/
def surfaceCurvatureType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (g : RiemannianMetric S) (o : Orientation S) (b₀ : BundleOrientation (tangentBundle S)),
    MatchesOrientation o b₀ →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (V : Set M) (hV : IsOpen V) (b : LocalFrame (tangentBundle S) V hV),
      isPositiveOrthonormalValue g b₀ b →
      let O := frameDomainValue S V hV
      ∀ (x : V) (hi : LinearIndependent ℝ ![b.basis x 0, b.basis x 1])
        (X : Fin 2 → TangentSpace O.manifold x),
        let L := _root_.SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion x
        evaluate (TangentSpace O.manifold x) 2
          ((curvatureMatrixValue (connectionMatrixValue C b) 0 1).val x) X =
          sectionalCurvature g R x.val (b.basis x 0) (b.basis x 1) hi *
            evaluate (TangentSpace S x.val) 2
              ((P202.VolumeData.volumeForm g o).field x.val) (fun i => L (X i))

end Specs.Geo0702.Euler.DiagonalForm
