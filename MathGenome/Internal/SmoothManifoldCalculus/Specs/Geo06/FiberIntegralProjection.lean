import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormPullback

/-! The base-first projection formula of D04.05 in nonnegative output degrees. -/

set_option autoImplicit false

namespace Specs.Geo06.FiberIntegralProjection

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.FormPullback (smoothPullbackValue)

universe u

/-- Projection formula for a form of degree at least the fiber rank, in
base-first order. Both sides have degree j + l. -/
def fiber_integral_projectionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ {j l : ℕ} (β : Field T j) (ω : Field S (l + (m - n))),
      IsRegularField V.target ⊤ j β → IsRegularField V.source ⊤ (l + (m - n)) ω →
      fiberIntegralInDegree o
          ((Nat.add_assoc j l (m - n)).symm ▸ fieldWedge (smoothPullbackValue S T p hp β) ω) =
        fieldWedge β (fiberIntegralInDegree o ω)

end Specs.Geo06.FiberIntegralProjection
