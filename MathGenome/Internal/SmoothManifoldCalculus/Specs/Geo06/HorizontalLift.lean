import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VerticalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothOrthogonalSplitting
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.SectionExtension

/-! The horizontal complement and horizontal lifting in GEO-06 D02.02. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Specs.Geo06.HorizontalLift

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.MetricSplittingData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.SectionExtensionData
open Specs.Geo06.VerticalBundle (VerticalTangentBundle verticalSpace)
open Specs.Geo06.TangentDifferential (differentialValue)

universe u

/-- For every smooth submersion of boundaryless manifolds and every smooth
metric on its tangent bundle, the actual orthogonal complement of the
vertical kernel is a smooth summand. The restricted differential is a smooth
isomorphism onto the actual tangent pullback. Its inverse applied to the
pulled-back field is the unique smooth horizontal lift. -/
def horizontal_liftType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    ∀ hp : IsSmoothMap S T p, IsSubmersion S T p →
    Nonempty (VerticalTangentBundle S T p hp) ∧
    ∀ V : VerticalTangentBundle S T p hp,
      letI := V.source.realization.space.topology
      letI := V.target.realization.space.topology
      letI := V.pullback.space.topology
      ∀ g : SmoothFiberMetric V.source.realization.space.bundle,
        ∃ W : OrthogonalSplitting V.source.realization.space.bundle g
            (verticalSpace S T p hp) (m - n),
          letI := W.right.topology
          ∃ e : SmoothBundleIso W.right.bundle V.pullback.space.bundle,
            (∀ x v, e.equiv x v = differentialValue S T p hp x v.val) ∧
            ∀ X : (y : N) → TangentSpace T y,
              SmoothSection V.target.realization.space.bundle X →
              SmoothSection V.pullback.space.bundle (fun x => X (p x)) ∧
              let Y := fun x => (e.equiv x).symm (X (p x))
              SmoothSection W.right.bundle Y ∧
              SmoothSection V.source.realization.space.bundle (fun x => (Y x).val) ∧
              (∀ x, differentialValue S T p hp x (Y x).val = X (p x)) ∧
              ∀ Z : (x : M) → orthogonal V.source.realization.space.bundle g
                  (verticalSpace S T p hp) x,
                SmoothSection W.right.bundle Z →
                (∀ x, differentialValue S T p hp x (Z x).val = X (p x)) →
                Z = Y

end Specs.Geo06.HorizontalLift
