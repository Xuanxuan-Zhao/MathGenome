import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative

/-! Global ordinary Stokes (GEO-06 C05.04). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.OrdinaryStokes

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.BoundaryOrientationData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.OrientationData

universe u

/-- Both integral arguments are compact continuous top forms. Their underlying
fields are the exterior derivative and the pullback by the actual inclusion. -/
def StokesIdentity {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold (n + 1) a M} (C : CotangentBundle S) (o : Orientation S)
    {B : SmoothManifold n .euclidean (intrinsicBoundary S)}
    (hB : IsNaturalBoundary S B) (q : Orientation B) (ω : Field S n) : Prop :=
  ∃ (η : CompactTopForm S) (β : CompactTopForm B),
    η.field = ExteriorDerivative.exteriorDerivativeValue C n ω ∧
    β.field = FormPullback.smoothPullbackValue B S Subtype.val hB.1 ω ∧
    OrientedIntegration.integralValue o η = OrientedIntegration.integralValue q β

/-- Stokes for the intrinsic boundary with its face smooth structure and
outward-first orientation. The boundary data are supplied by the theorem. -/
def stokesType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) a M) (C : CotangentBundle S) (o : Orientation S)
    (ω : Field S n), IsRegularField C 1 n ω → IsCompact (sectionSupport ω) →
    let A := IntrinsicBoundary.faceRestrictionAtlasValue (intrinsicBoundary S)
      S.smoothStructure.val
    ∃ (B : SmoothManifold n .euclidean (intrinsicBoundary S))
      (hB : IsNaturalBoundary S B) (q : Orientation B),
      B.topologicalManifold.atlas = A ∧
      B.smoothStructure.val = maximalExtension (⊤ : ℕ∞) A ∧
      IsInducedOrientation o q ∧ StokesIdentity C o hB q ω

/-- The same identity for any presentation of the natural boundary structure
and its induced orientation. -/
def stokes_on_natural_boundaryType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) a M) (C : CotangentBundle S) (o : Orientation S)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S))
    (hB : IsNaturalBoundary S B) (q : Orientation B), IsInducedOrientation o q →
    ∀ ω : Field S n, IsRegularField C 1 n ω → IsCompact (sectionSupport ω) →
      StokesIdentity C o hB q ω

/-- On a compact bulk manifold every form has compact support. -/
def compact_supportType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold (n + 1) a M) (ω : Field S n), IsCompact (sectionSupport ω)

/-- In the empty boundary case the integral on the right of Stokes is zero. -/
def empty_boundary_integralType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) a M) (B : SmoothManifold n .euclidean (intrinsicBoundary S))
    (q : Orientation B), intrinsicBoundary S = ∅ →
    ∀ β : CompactTopForm B, OrientedIntegration.integralValue q β = 0

end Specs.Geo06.OrdinaryStokes
