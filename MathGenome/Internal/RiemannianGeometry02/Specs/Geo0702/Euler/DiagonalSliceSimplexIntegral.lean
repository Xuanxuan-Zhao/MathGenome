import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTubeTransfer
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntegrationCochainMap

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo0702.Euler.DiagonalSliceSimplexIntegral

open Bundle
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.OrientationData
open _root_.SmoothManifolds.CornerData (simplexBarycentric simplexSet)
open _root_.SmoothManifolds.SmoothSingularData (Simplex SingularSimplex)
open _root_.SmoothManifolds.IntegrationCochainData (simplexIntegral)
open P202.ConnectionData P202.MetricData P202.GeodesicData
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DiagonalTubeTransfer

universe u

/-- Compare the oriented slice integral of the transferred form with the
simplex integral of its source form in positive orthonormal coordinates. -/
def diagonalSliceSimplexIntegralType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (hS : _root_.Geo0702.IsClosedManifold S) (g : RiemannianMetric S) (o : Orientation S)
    {ε r₁ R : ℝ} (hr : 0 < r₁) (hrR : r₁ < R) (hRε : R < ε)
    {h : OpenPartialHomeomorph (Phase S) (M × M)}
    {P : SmoothManifold (n+n) .euclidean (M × M)},
    let T := (tangentBundle S).totalManifold
    ∀ {θ : smoothFormValue T n} {e : smoothFormValue S n} {U : smoothFormValue P n},
    IsDiagonalTubeTransfer g ε h P θ e U →
    (∀ w, r₁ ≤ radius g w → θ.val w = 0) →
    ∀ (x : M) (v : Module.Basis (Fin n) ℝ (TangentSpace S x)),
    (∀ i j, g.form x (v i) (v j) = if i = j then 1 else 0) →
    IsPositive (o.val x) (exteriorPower.ιMulti ℝ n v) →
    ∀ (A : Euclidean n ≃ᵃ[ℝ] Euclidean n),
    0 < LinearMap.det A.linear.toLinearMap →
    (∀ z : Euclidean n, ‖z‖ ≤ r₁ → ∀ j, 0 < simplexBarycentric (A.symm z) j) →
    (∀ z ∈ simplexSet n, tangentNorm g x (v.equivFun.symm (A z)) < R) →
    ∀ σ : SingularSimplex T n,
    (∀ z : Simplex n, σ.val z =
      (⟨x, v.equivFun.symm (A z.val)⟩ : TotalSpace (Euclidean n) (TangentSpace S))) →
    ∃ hf : IsSmoothMap S P (fun y => (x,y)),
      let β := (pullbackValue (S := S) (T := P) (fun y => (x,y)) hf n).toFun U
      ∃ hc : IsCompact (sectionSupport β.val),
        integrateValue o β hc = simplexIntegral T (cotangentValue T) θ.val σ

end Specs.Geo0702.Euler.DiagonalSliceSimplexIntegral
