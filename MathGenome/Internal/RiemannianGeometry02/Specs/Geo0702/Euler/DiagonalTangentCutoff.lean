import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalForm

/-! The part of the diagonal form construction on the realized tangent bundle. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

namespace Specs.Geo0702.Euler.DiagonalTangentCutoff

open Set Bundle
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
open P202.MetricData P202.ConnectionData
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.Pfaffian (frameDomainValue)
open Specs.Geo0702.Euler.AngularForm (nonzeroSet projection)
open Specs.Geo0702.Euler.AngularPeriod (angularDomain)
open Specs.Geo0702.Euler.DiagonalForm (radius)
open _root_.Specs.Geo06.DifferentialForms (scalarEquivValue)

universe u

/-- The cutoff expression extends over the zero section as a closed form.
The cutoff ends at (s), strictly inside the prescribed outer radius. -/
def tangentCutoffType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (e : smoothFormValue S (2*m))
    {h0 : IsOpen (nonzeroSet (2*m) (TangentSpace S))}
    (hp : IsSmoothMap (angularDomain (tangentBundle S) h0) S
      (projection (r := 2*m) (E := TangentSpace S)))
    (ψ : smoothFormValue (angularDomain (tangentBundle S) h0) (2*m-1)),
    let B := tangentBundle S
    let T := B.totalManifold
    let T₀ := angularDomain B h0
    let p := projection (r := 2*m) (E := TangentSpace S)
    cast (congrArg (smoothFormValue T₀) (by omega : (2*m-1)+1 = 2*m))
        ((exteriorDerivativeValue T₀ (2*m-1)).toFun ψ) =
      -((pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e) →
    ∀ (r₀ s r₁ : ℝ), 0 < r₀ → r₀ < s → s < r₁ →
      ∃ (χ : ℝ → ℝ) (ρ : smoothFormValue T 0) (θ : smoothFormValue T (2*m)),
        ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
        (∀ r, 0 ≤ r → r ≤ r₀ → χ r = 1) ∧ (∀ r ≥ s, χ r = 0) ∧
        (scalarEquivValue T).toFun ρ.val = χ ∘ radius g ∧
        let α := (pullbackValue (S := T) (T := S) TotalSpace.proj B.projection_smooth (2*m)).toFun e
        (∀ w, radius g w < r₀ → θ.val w = α.val w) ∧
        (∀ w, r₁ ≤ radius g w → θ.val w = 0) ∧
        (let j := (frameDomainValue T (nonzeroSet (2*m) (TangentSpace S)) h0).smooth_inclusion
         let ρ₀ := (pullbackValue (S := T₀) (T := T) Subtype.val j 0).toFun ρ
         (pullbackValue (S := T₀) (T := T) Subtype.val j (2*m)).toFun θ =
           cast (congrArg (smoothFormValue T₀) (Nat.zero_add (2*m)))
             (wedgeValue (S := T₀) ρ₀ ((pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e)) -
           cast (congrArg (smoothFormValue T₀) (by omega : 1+(2*m-1) = 2*m))
             (wedgeValue (S := T₀) ((exteriorDerivativeValue T₀ 0).toFun ρ₀) ψ)) ∧
        (exteriorDerivativeValue T (2*m)).toFun θ = 0

end Specs.Geo0702.Euler.DiagonalTangentCutoff
