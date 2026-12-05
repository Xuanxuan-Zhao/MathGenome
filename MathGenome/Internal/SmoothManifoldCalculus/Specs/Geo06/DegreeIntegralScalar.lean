import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormSupport
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Boundary

/-! The real scalar in GEO-06 C06.10, before its identification with the
signed count of a regular fiber. -/

set_option autoImplicit false

namespace Specs.Geo06.DegreeIntegralScalar

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.LocalIntegrationData

universe u

/-- The integration formula for all compactly supported smooth top forms.
The pullback field is bundled with its continuity and compact support in order
to take its oriented integral. -/
def real_scalar_exists_uniqueType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    ∀ (o : Orientation S) (q : Orientation T) (A : CotangentBundle T)
      (f : M → N) (hf : IsSmoothMap S T f), ManifoldMapClasses.IsProperValue f →
      ∃! r : ℝ, ∀ η : CompactTopForm T, IsRegularField A ⊤ n η.field →
        ∃ ξ : CompactTopForm S,
          ξ.field = FormPullback.smoothPullbackValue S T f hf η.field ∧
          OrientedIntegration.integralValue o ξ = r * OrientedIntegration.integralValue q η

/-- The compactly supported smooth test forms include one with integral one. -/
def exists_unit_integralType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N] [ConnectedSpace N]
    (T : SmoothManifold n a N), intrinsicBoundary T = ∅ →
    ∀ (q : Orientation T) (A : CotangentBundle T),
      ∃ η : CompactTopForm T, IsRegularField A ⊤ n η.field ∧
        OrientedIntegration.integralValue q η = 1

end Specs.Geo06.DegreeIntegralScalar
