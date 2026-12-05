import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Corners.Stokes

/-! The coordinate calculation and relative-chart extension in GEO-06 D01.04. -/

set_option autoImplicit false

noncomputable section

namespace Specs.Geo06.OrthantStokes

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.LocalStokesData
  _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerStokesData
  _root_.SmoothManifolds.CornerOrientationData
  _root_.SmoothManifolds.OrientationData MeasureTheory Set
open scoped BigOperators Topology Classical

/-- Stokes in the standard orientation, including integrability on the closed
orthant and on every constrained face. The ambient dimension is `n+1`. -/
abbrev local_orthant_stokesType :=
  _root_.Specs.SmoothManifolds.Corners.Stokes.local_orthant_stokesType

/-- In either bulk orientation the signed face coefficient evaluates the
pullback by the actual inclusion, whose differential inserts a zero. -/
def face_pullback_coefficientType : Prop :=
  ∀ (n : ℕ) (positive : Bool) (ω : CoordinateForm (n+1) n)
    (i : Fin (n+1)) (y : Euclidean n),
    signValue positive * orthantBoundaryCoefficient ω i y =
      faceSign (signValue positive) i *
        ω (i.insertNth 0 y) (fun j => faceInsertion i (frame n j))

/-- Wedging the omitted coordinate frame after the outward normal gives the
sign `(-1)^(i+1)` for the zero-based coordinate `i`. -/
def outward_first_signType : Prop :=
  ∀ (n : ℕ) (i : Fin (n+1)),
    ExteriorAlgebra.ι ℝ (-(frame (n+1) i)) *
      ExteriorAlgebra.ιMulti ℝ n (i.removeNth (frame (n+1))) =
      (-1 : ℝ)^(i.val+1) • ExteriorAlgebra.ιMulti ℝ (n+1) (frame (n+1))

/-- A single omitted coefficient contributes its negative trace on a
constrained face and contributes zero in an unconstrained direction. -/
def coordinate_derivative_integralType : Prop :=
  ∀ (n : ℕ) (k : Fin (n+2)) (ω : CoordinateForm (n+1) n)
    (i : Fin (n+1)),
    LocallyContDiffOn 1 (orthantSet (n+1) k) (fun x => ω x.val) →
    HasCompactSupport (fun x : Orthant (n+1) k => ω x.val) →
    let D := fun x => fderivWithin ℝ (signedOmittedCoefficient ω i)
      (orthantSet (n+1) k) x (frame (n+1) i)
    IntegrableOn D (orthantSet (n+1) k) ∧
      (∫ x in orthantSet (n+1) k, D x) =
        if i.val < k.val then
          -(∫ y in orthantFaceSet k i, signedOmittedCoefficient ω i (i.insertNth 0 y))
        else 0

/-- Stokes for either choice of bulk orientation, with the same orientation
factor on every induced boundary term. -/
def oriented_orthant_stokesType : Prop :=
  ∀ (n : ℕ) (k : Fin (n+2)) (positive : Bool) (ω : CoordinateForm (n+1) n),
    LocallyContDiffOn 1 (orthantSet (n+1) k) (fun x => ω x.val) →
    HasCompactSupport (fun x : Orthant (n+1) k => ω x.val) →
    (∫ x in orthantSet (n+1) k, signValue positive * orthantBulkCoefficient k ω x) =
      ∑ i : Fin (n+1), if i.val < k.val then
        ∫ y in orthantFaceSet k i, signValue positive * orthantBoundaryCoefficient ω i y
      else 0

/-- Zero extension of a compactly supported relative-chart form retains local
ambient C¹ regularity on the entire orthant, including its actual faces.
At points of the sector outside the chart the extension vanishes on an
ambient neighborhood. -/
def zero_extensionType : Prop :=
  ∀ (d r : ℕ) (k : Fin (d+1)) (U : Set (Orthant d k)) (hU : IsOpen U)
    (ω : U → (Euclidean d) [⋀^Fin r]→L[ℝ] ℝ),
    LocallyContDiffAlong 1 (fun x : U => x.val.val) ω →
    HasCompactSupport ω →
    let W : CoordinateForm d r := fun x =>
      if hx : x ∈ orthantSet d k then
        if hu : (⟨x, hx⟩ : Orthant d k) ∈ U then ω ⟨⟨x, hx⟩, hu⟩ else 0
      else 0
    LocallyContDiffOn 1 (orthantSet d k) (fun x => W x.val) ∧
      HasCompactSupport (fun x : Orthant d k => W x.val) ∧
      ∀ x : Orthant d k, x ∉ U → W =ᶠ[𝓝 x.val] (fun _ => 0)

end Specs.Geo06.OrthantStokes
