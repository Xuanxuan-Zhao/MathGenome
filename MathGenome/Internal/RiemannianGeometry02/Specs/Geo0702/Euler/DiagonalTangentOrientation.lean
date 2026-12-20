import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalForm

set_option autoImplicit false

namespace Specs.Geo0702.Euler.DiagonalTangentOrientation

open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.OrientationData
open P202.ConnectionData (tangentBundle)
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Euler.DiagonalForm (MatchesOrientation)

universe u

/-- The intrinsic determinant-ray orientation determines a smooth tangent bundle orientation. -/
def tangentOrientationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (_ : 0 < n) (o : Orientation S),
    ∃ b : BundleOrientation (tangentBundle S), MatchesOrientation o b

end Specs.Geo0702.Euler.DiagonalTangentOrientation
