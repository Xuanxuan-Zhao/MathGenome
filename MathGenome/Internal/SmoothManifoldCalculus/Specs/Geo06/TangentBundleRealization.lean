import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleGluing
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleOperations

/-! The canonical tangent bundle of C02.03 in the smooth vector bundle interface
of C02.06. -/

namespace Specs.Geo06.TangentBundleRealization

open _root_.SmoothManifolds
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleOperationsData

universe u

/-- Every canonical tangent atlas yields a rank-`n` smooth vector bundle on the
actual germ derivation fibers. Its trivializations use the original base chart
domains and tangent coordinates, and the canonical identification of total
spaces is smooth in both directions. In particular it is a homeomorphism and
preserves the maximal smooth structures. The total-space identification also
intertwines projection and zero section by their definitions. -/
def exists_tangentRealizationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M)
    (TB : Specs.Geo06.TangentBundleStructure.TangentBundleStructureValue S),
    Nonempty (TangentRealization TB)

end Specs.Geo06.TangentBundleRealization
