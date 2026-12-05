import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.LocalStokes
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.Boundary

/-! C05.04 on the two full coordinate models, with its intrinsic chart application. -/

set_option autoImplicit false

noncomputable section

namespace Specs.Geo06.ModelStokes

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.BoundaryOrientationData _root_.SmoothManifolds.LocalIntegrationData
  _root_.SmoothManifolds.LocalStokesData MeasureTheory

universe u

/-- The standard full-space and half-space integrals in dimension `n+1`.
The half-space hypothesis uses local C¹ extensions and relative compact support.
The face coefficient evaluates the pullback by the tangential inclusion,
with its outward-first sign. -/
abbrev local_stokesType :=
  Specs.SmoothManifolds.Integration.LocalStokes.local_stokesType

/-- In dimension one the boundary consists of the negatively oriented point. -/
def left_endpoint_integralType : Prop :=
  ∀ (ω : CoordinateForm 1 0),
    (∫ y : Euclidean 0, boundaryCoefficient ω y) = -ω 0 (fun i => Fin.elim0 i)

/-- The local formula in an ordinary chart uses the common exterior derivative,
the actual inclusion pullback, and the signed integrals of continuous top forms.
The closed support can meet the true boundary. -/
def chart_supported_stokesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n+1) a M) (C : CotangentBundle S)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S))
    (hB : IsNaturalBoundary S B) (o : Orientation S) (q : Orientation B),
    IsInducedOrientation o q →
    ∀ (c : ModelChart (n+1) a M), c ∈ S.smoothStructure.val →
    ∀ (ω : Field S n), IsRegularField C 1 n ω → IsCompact (sectionSupport ω) →
    sectionSupport ω ⊆ c.source →
    ∃ (η : CompactTopForm S) (β : CompactTopForm B),
      η.field = ExteriorDerivative.exteriorDerivativeValue C n ω ∧
      β.field = FormPullback.smoothPullbackValue B S Subtype.val hB.1 ω ∧
      OrientedIntegration.integralValue o η = OrientedIntegration.integralValue q β

end Specs.Geo06.ModelStokes
