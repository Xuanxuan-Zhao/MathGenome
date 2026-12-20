import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalForm
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTubeTransfer

/-! The oriented mass of the slice of the transferred cutoff form. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2500000

noncomputable section

namespace Specs.Geo0702.Euler.DiagonalSliceMass

open Bundle Set
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.OrientationData
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.ExponentialData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.AngularPeriod
open Specs.Geo0702.Euler.DiagonalForm (MatchesOrientation)
open Specs.Geo0702.Euler.DiagonalTubeTransfer (radius IsDiagonalTubeTransfer)
open _root_.Specs.Geo06.DifferentialForms (scalarEquivValue)

universe u

/-- The angular periods and the cutoff identity refer to the same forms on the
realized tangent bundle. The simplex can be chosen inside the endpoint tube
with the entire outer cutoff ball in its interior. -/
def diagonalSliceMassType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (2*m) .euclidean M}
    (hm : 0 < m) (g : RiemannianMetric S) (o : Orientation S),
    _root_.Geo0702.IsClosedManifold S →
    let B := tangentBundle S
    let T := B.totalManifold
    ∀ (b : BundleOrientation B), MatchesOrientation o b →
    ∀ (e : smoothFormValue S (2*m))
      (h₀ : IsOpen (nonzeroSet (2*m) (TangentSpace S))),
    let T₀ := angularDomain B h₀
    let p := projection (r := 2*m) (E := TangentSpace S)
    ∀ (hp : IsSmoothMap T₀ S p) (Ψ : smoothFormValue T₀ (2*m-1)),
    cast (congrArg (smoothFormValue T₀) (by omega : (2*m-1)+1 = 2*m))
      ((exteriorDerivativeValue T₀ (2*m-1)).toFun Ψ) =
        -((pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e) →
    (∀ x : M,
      baseRestriction (B := B) x e ∧
      (∃ q, IsPositiveOrthonormalBasis (B := B) g b x q) ∧
      ∀ q, IsPositiveOrthonormalBasis (B := B) g b x q →
        spherePeriod (B := B) (hU := h₀) hm g x q Ψ ∧ affineSimplexPeriod (B := B) (hU := h₀) hm x q e Ψ) →
    ∀ (ε r₀ r₁ : ℝ) (h : OpenPartialHomeomorph (Phase S) (M × M))
      (P : SmoothManifold ((2*m)+(2*m)) .euclidean (M × M))
      (χ : ℝ → ℝ) (ρ : smoothFormValue T 0)
      (θ : smoothFormValue T (2*m)) (U : smoothFormValue P (2*m)),
    0 < r₀ → r₀ < r₁ → r₁ < ε / (4 * (2 * (m : ℝ) + 1)) →
    (∀ r, 0 ≤ r → r ≤ r₀ → χ r = 1) → (∀ r ≥ r₁, χ r = 0) →
    (scalarEquivValue T).toFun ρ.val = χ ∘ radius (S := S) g →
    (∀ w, radius (S := S) g w < r₀ → θ.val w =
      ((pullbackValue (S := T) (T := S) TotalSpace.proj B.projection_smooth (2*m)).toFun e).val w) →
    (∀ w, r₁ ≤ radius (S := S) g w → θ.val w = 0) →
    (let j := (frameDomainValue T (nonzeroSet (2*m) (TangentSpace S)) h₀).smooth_inclusion
     let ρ₀ := (pullbackValue (S := T₀) (T := T) Subtype.val j 0).toFun ρ
     (pullbackValue (S := T₀) (T := T) Subtype.val j (2*m)).toFun θ =
       cast (congrArg (smoothFormValue T₀) (Nat.zero_add (2*m)))
         (wedgeValue (S := T₀) ρ₀ ((pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e)) -
       cast (congrArg (smoothFormValue T₀) (by omega : 1+(2*m-1) = 2*m))
         (wedgeValue (S := T₀) ((exteriorDerivativeValue T₀ 0).toFun ρ₀) Ψ)) →
    IsDiagonalTubeTransfer (S := S) g ε h P θ e U →
    ∀ x : M,
      ∃ hf : IsSmoothMap S P (fun y => (x, y)),
        let β := (pullbackValue (S := S) (T := P) (fun y => (x, y)) hf (2*m)).toFun U
        ∃ hc : IsCompact (sectionSupport β.val), integrateValue o β hc = 1

end Specs.Geo0702.Euler.DiagonalSliceMass
