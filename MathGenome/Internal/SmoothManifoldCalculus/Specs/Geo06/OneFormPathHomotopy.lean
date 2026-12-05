import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OneFormPeriods
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.ClosedOneFormPeriods

/-! Homotopy invariance and simply connected exactness for closed one-forms (GEO-06 C04.06). -/

set_option autoImplicit false

namespace Specs.Geo06.OneFormPathHomotopy

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.PathIntegrationData
open _root_.SmoothManifolds.ClosedOneFormPeriodData (EndpointHomotopic)

universe u

/-- Only the two paths being integrated are required to be piecewise smooth.
The homotopy is continuous and fixes both endpoints. -/
def homotopy_invarianceType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B), ExteriorDerivative.exteriorDerivativeValue C 1 ω.field = 0 →
    ∀ (γ η : ℝ → M) (a b c d : ℝ),
      PiecewiseSmoothOn S γ a b → PiecewiseSmoothOn S η c d →
      EndpointHomotopic γ η a b c d →
      PathIntegrals.pathIntegralValue S ω.field γ a b =
        PathIntegrals.pathIntegralValue S ω.field η c d

/-- Every closed smooth one-form on a simply connected ordinary manifold has
a globally defined smooth scalar primitive. -/
def simply_connected_exactType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B), SimplyConnectedSpace M →
    ExteriorDerivative.exteriorDerivativeValue C 1 ω.field = 0 →
    OneFormPeriods.IsExactValue C ω.field

end Specs.Geo06.OneFormPathHomotopy
