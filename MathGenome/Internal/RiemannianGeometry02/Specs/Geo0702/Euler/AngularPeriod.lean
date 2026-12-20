import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularForm
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.SphereNormalization
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Comparison.SimplexPullbackIntegral

/-! Periods of the angular transgression on the oriented fibres. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 500000

noncomputable section

namespace Specs.Geo0702.Euler.AngularPeriod

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
open _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds.FiniteRegularityData (chartDerivative)
open _root_.SmoothManifolds.RegularDomainData _root_.SmoothManifolds.BoundaryData
open _root_.SmoothManifolds.ClassicalData
open _root_.SmoothManifolds.ClassicalIntegralData _root_.SmoothManifolds.LocalIntegrationData
open _root_.SmoothManifolds.SmoothSingularData
open _root_.SmoothManifolds.CornerData (simplexSet simplexBarycentric)
open _root_.SmoothManifolds.IntegrationCochainData (simplexIntegral)
open _root_.SmoothManifolds.ExteriorData (evaluate)
open _root_.Geo0702.BundleData (IsMetricCompatible IsParallelSection)
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.ConnectionData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra Specs.Geo0702.Euler.PfaffianVariation
open Specs.Geo0702.Euler.AngularForm
open Bundle Module

universe u v

section Fibre

variable {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

def fibreVector {p : M} (e : Basis (Fin (2*m)) ℝ (E p)) (x : Euclidean ((2*m-1)+1))
    (hm : 0 < m) : E p :=
  e.equivFun.symm (fun i => x (Fin.cast (by omega : 2*m = (2*m-1)+1) i))

def fibreTotalInclusion (p : M) (x : E p) : TotalSpace (Euclidean (2*m)) E := ⟨p, x⟩

def IsPositiveOrthonormalBasis (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (p : M) (e : Basis (Fin (2*m)) ℝ (E p)) : Prop :=
  (∀ i j, g.form p (e i) (e j) = if i = j then 1 else 0) ∧
    e.orientation = o.fiber p

abbrev angularDomain (B : SmoothVectorBundle S (2*m) ι E)
    (hU : IsOpen (nonzeroSet (2*m) E)) :=
  (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold

variable {hU : IsOpen (nonzeroSet (2*m) E)}

/-- Use the outward-first orientation of the coordinate unit ball, and
integrate the actual pullback of the angular form under the positive
orthonormal identification of its boundary with the given fibre sphere. -/
def spherePeriod (hm : 0 < m) (g : SmoothFiberMetric B) (p : M)
    (e : Basis (Fin (2*m)) ℝ (E p)) (Ψ : smoothFormValue (angularDomain B hU) (2*m-1)) : Prop :=
  let q := 2*m-1
  let D := SphereNormalization.closedUnitBall (q+1)
  ∃ (T : SmoothManifold (q+1) .euclidean (Euclidean (q+1)))
    (R : SmoothManifold (q+1) .halfSpace D) (G : DomainGeometry T D R),
    IsRegularDomain T D R ∧
    Subtype.val '' intrinsicBoundary R = SphereNormalization.unitSphere (q+1) ∧
    ∃ (f : intrinsicBoundary R → Punctured (r := 2*m) (E := E))
      (_hf : IsSmoothMap G.boundary (angularDomain B hU) f),
      (∀ x, (f x).val = fibreTotalInclusion (m := m) p (fibreVector (m := m) e x.val.val hm)) ∧
      ∃ β : CompactTopForm G.boundary,
        (∀ x (c : ModelChart q .euclidean (intrinsicBoundary R))
          (hc : c ∈ G.boundary.smoothStructure.val) (hx : x ∈ c.source)
          (d : ModelChart (n+2*m) (productKind n a (2*m) .euclidean)
            (Punctured (r := 2*m) (E := E)))
          (hd : d ∈ (angularDomain B hU).smoothStructure.val) (hy : f x ∈ d.source)
          (V : Fin q → TangentSpace G.boundary x),
          let C := (cotangentValue G.boundary).tangent.fiberCoordinates.equiv c hc x hx
          let L := (cotangentValue (angularDomain B hU)).tangent.fiberCoordinates.equiv
            d hd (f x) hy
          evaluate (TangentSpace G.boundary x) q (β.field x) V =
            evaluate (TangentSpace (angularDomain B hU) (f x)) q (Ψ.val (f x))
              (fun i => L.symm (chartDerivative c d f x (C (V i))))) ∧
        _root_.Specs.Geo06.OrientedIntegration.integralValue G.boundaryOrientation β = 1

/-- The boundary is the sum of the ordered affine faces with the signs of the
simplicial boundary. The requirement that zero be strictly inside is expressed
by positive barycentric coordinates of its inverse image. -/
def affineSimplexPeriod (hm : 0 < m) (p : M)
    (e : Basis (Fin (2*m)) ℝ (E p)) (ω : smoothFormValue S (2*m))
    (Ψ : smoothFormValue (angularDomain B hU) (2*m-1)) : Prop :=
  let q := 2*m-1
  let U := B.totalManifold
  let α : smoothFormValue U (2*m) :=
    pullbackValue (S := U) (T := S) Bundle.TotalSpace.proj B.projection_smooth (2*m) ω
  let α' : smoothFormValue U (q+1) :=
    cast (congrArg (smoothFormValue U) (by dsimp [q]; omega : 2*m = q+1)) α
  ∀ (A : Euclidean (q+1) ≃ᵃ[ℝ] Euclidean (q+1)),
    0 < LinearMap.det A.linear.toLinearMap →
    (∀ j, 0 < simplexBarycentric (A.symm 0) j) →
    ∃ (σ : SingularSimplex U (q+1))
      (τ : Fin (q+2) → SingularSimplex (angularDomain B hU) q),
      (∀ x, σ.val x = fibreTotalInclusion (m := m) p (fibreVector (m := m) e (A x.val) hm)) ∧
      (∀ j x, (τ j |>.val x).val = σ.val (face j x)) ∧
      let s := ∑ j : Fin (q+2), (-1 : ℝ)^j.val *
        simplexIntegral (angularDomain B hU) (cotangentValue (angularDomain B hU)) Ψ.val (τ j)
      let b := simplexIntegral U (cotangentValue U) α'.val σ
      b = 0 ∧ s = 1 ∧ b - (-s) = 1

/-- The pullback of the base Euler form to an entire fibre is zero. -/
def baseRestriction (p : M) (ω : smoothFormValue S (2*m)) : Prop :=
  letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
  ∃ (F : SmoothManifold (2*m) .euclidean (E p))
      (_h : IsSmoothEmbedding F B.totalManifold (fibreTotalInclusion (m := m) p)),
    ∃ hp : IsSmoothMap F S (fun _ => p),
      pullbackValue (fun _ : E p => p) hp (2*m) ω = 0

end Fibre

/-- The specified angular transgression has unit periods, with the
relative pair evaluated by bulk integral minus boundary integral. -/
def angularPeriodType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form),
    ∃ hU : IsOpen (nonzeroSet (2*m) E),
      let T := (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold
      let p : Punctured (r := 2*m) (E := E) → M := projection
      ∃ hp : IsSmoothMap T S p,
        let P := P202.PullbackData.bundle B T p hp
        letI := P.space.topology
        let D := P202.Geometry.PullbackConnections.pullback B p hp P C
        ∃ (g' : SmoothFiberMetric P.space.bundle) (o' : BundleOrientation P.space.bundle)
          (s : Section P.space.bundle) (D₁ : Connection P.space.bundle)
          (hD : IsMetricCompatible D g'.form) (hD₁ : IsMetricCompatible D₁ g'.form),
          (∀ z, g'.form z = g.form (projection z)) ∧
          (∀ z, o'.fiber z = o.fiber (projection z)) ∧
          (∀ z, s.val z = normalizedVector g z) ∧
          (∀ X z x y, g'.form z (correction g' D s X z x) y =
            -g'.form z x (correction g' D s X z y)) ∧
          (∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
            correction g' D s X z (f.val z)) ∧
          IsParallelSection D₁ s ∧
          (∀ U hV (e : LocalFrame P.space.bundle U hV),
            isPositiveOrthonormalValue g' o' e →
            pfaffianValue (m := m) (curvatureMatrixValue (connectionMatrixValue D₁ e)) = 0) ∧
          ∃ (ω : smoothFormValue S (2*m)) (Ψ : smoothFormValue T (2*m-1)),
            IsEulerForm hm g o C hC ω ∧
            (∀ U hV (e : LocalFrame P.space.bundle U hV),
              isPositiveOrthonormalValue g' o' e →
              IsPolynomialIntegral (2*m-1) (fun t =>
                let A₀ := connectionMatrixValue D e
                let A₁ := connectionMatrixValue D₁ e
                let Ω := curvatureMatrixValue (affineMatrix A₀ A₁ t)
                angularIntegrand hm (A₁ - A₀) Ω)
                (pullbackValue Subtype.val
                  (frameDomainValue T U hV).smooth_inclusion (2*m-1) Ψ)) ∧
            cast (congrArg (smoothFormValue T) (by omega : (2*m-1)+1 = 2*m))
              (exteriorDerivativeValue T (2*m-1) Ψ) = -pullbackValue p hp (2*m) ω ∧
            (∃ Q : SmoothManifold (n+(2*m-1)) a (SphereBundle g),
              IsSmoothEmbedding Q T Subtype.val ∧
              ∃ hr : IsSmoothMap T Q (radialProjection g),
                ∃ ψ : smoothFormValue Q (2*m-1),
                  Ψ = pullbackValue (radialProjection g) hr (2*m-1) ψ) ∧
            fibreAreaType (g := g) hm o g' o' D D₁ Ψ ∧
            ∀ p : M,
              baseRestriction (B := B) p ω ∧
              (∃ e, IsPositiveOrthonormalBasis g o p e) ∧
              ∀ e, IsPositiveOrthonormalBasis g o p e →
                spherePeriod (hU := hU) hm g p e Ψ ∧
                affineSimplexPeriod (hU := hU) hm p e ω Ψ

end Specs.Geo0702.Euler.AngularPeriod
