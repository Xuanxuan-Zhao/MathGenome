import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularPeriod
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTubeTransfer

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo0702.Euler.DiagonalCutoffSimplexPeriod

open Bundle Set Module
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData
open _root_.SmoothManifolds.SmoothSingularData (SingularSimplex)
open _root_.SmoothManifolds.CornerData (simplexBarycentric)
open _root_.SmoothManifolds.IntegrationCochainData (simplexIntegral)
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.ConnectionData P202.MetricData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.AngularPeriod
open Specs.Geo0702.Euler.DiagonalTubeTransfer (radius)
open _root_.Specs.Geo06.DifferentialForms (scalarEquivValue)

universe u

/-- The cutoff form has unit integral over each positively oriented affine
fibre simplex whose strict barycentric interior contains the outer cutoff ball
in orthonormal coordinates. -/
def diagonalCutoffSimplexPeriodType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S),
    let B := tangentBundle S
    let T := B.totalManifold
    ∀ (b : BundleOrientation B) (e : smoothFormValue S (2*m))
      (h₀ : IsOpen (nonzeroSet (2*m) (TangentSpace S))),
    let T₀ := angularDomain B h₀
    let p := projection (r := 2*m) (E := TangentSpace S)
    ∀ (hp : IsSmoothMap T₀ S p) (Ψ : smoothFormValue T₀ (2*m-1)),
    cast (congrArg (smoothFormValue T₀) (by omega : (2*m-1)+1 = 2*m))
      ((exteriorDerivativeValue T₀ (2*m-1)).toFun Ψ) =
        -((pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e) →
    ∀ (r₀ r₁ : ℝ) (χ : ℝ → ℝ) (ρ : smoothFormValue T 0)
      (θ : smoothFormValue T (2*m)),
    0 < r₀ → r₀ < r₁ →
    (∀ r, 0 ≤ r → r ≤ r₀ → χ r = 1) → (∀ r ≥ r₁, χ r = 0) →
    (scalarEquivValue T).toFun ρ.val = χ ∘ radius (S := S) g →
    (∀ w, radius (S := S) g w < r₀ → θ.val w =
      ((pullbackValue (S := T) (T := S) TotalSpace.proj B.projection_smooth (2*m)).toFun e).val w) →
    (let j := (frameDomainValue T (nonzeroSet (2*m) (TangentSpace S)) h₀).smooth_inclusion
     let ρ₀ := (pullbackValue (S := T₀) (T := T) Subtype.val j 0).toFun ρ
     (pullbackValue (S := T₀) (T := T) Subtype.val j (2*m)).toFun θ =
       cast (congrArg (smoothFormValue T₀) (Nat.zero_add (2*m)))
         (wedgeValue (S := T₀) ρ₀ ((pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e)) -
       cast (congrArg (smoothFormValue T₀) (by omega : 1+(2*m-1) = 2*m))
         (wedgeValue (S := T₀) ((exteriorDerivativeValue T₀ 0).toFun ρ₀) Ψ)) →
    ∀ (x : M) (v : Basis (Fin (2*m)) ℝ (TangentSpace S x)),
      IsPositiveOrthonormalBasis (B := B) g b x v →
      affineSimplexPeriod (B := B) (hU := h₀) hm x v e Ψ →
      ∀ (A : Euclidean (2*m) ≃ᵃ[ℝ] Euclidean (2*m)),
        0 < LinearMap.det A.linear.toLinearMap →
        (∀ z, ‖z‖ ≤ r₁ → ∀ j, 0 < simplexBarycentric (A.symm z) j) →
        ∃ σ : SingularSimplex T (2*m),
          (∀ z, σ.val z = ⟨x, v.equivFun.symm (A z.val)⟩) ∧
          simplexIntegral T (cotangentValue T) θ.val σ = 1

end Specs.Geo0702.Euler.DiagonalCutoffSimplexPeriod
